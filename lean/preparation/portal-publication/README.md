# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sprague–Grundy values of near-square rectairs in CRIM (Conjecture 3 as printed)

## Original statement

    For every integer $r\ge 7$ and every integer $k$ with $0\le k<\min(r,r-1)$, Conjecture 3 asserts
    $$
    G(R^k_{r,r-1})=
    \begin{cases}
    3 & \text{if } k=r-2\text{ and }r\text{ is odd},\\
    1 & \text{otherwise}.
    \end{cases}
    $$
    It also asserts
    $$
    G(R^1_{3,2})=G(R^3_{5,4})=3,\qquad G(R^2_{4,3})=2,\qquad G(R^4_{6,5})=5.
    $$
    The final sentence assigns value $1$ to all other rectairs. On its literal reading, using the paper’s definition of rectair, this applies to the empty partition and every nonempty rectair outside the displayed family and the four listed cases.

## Source or original work

    Ina Bašić, Eric Gottlieb and Matjaž Krnc, CRIM: A Natural Game on Integer Partitions, arXiv:2606.16828v1 (15 June 2026). DOI 10.48550/arXiv.2606.16828. Section 5, Conjecture 3, page 18 in both the printed text and the PDF.

## Definitions and assumptions

    An integer partition is a weakly decreasing list of positive integers, possibly empty. A nonempty rectair has the form $R^k_{r,c}=[c^{\,r-k},c-1,\ldots,c-k]$ for positive integers $r,c$ and an integer $0\le k<\min(r,c)$. It consists of $r-k$ copies of $c$ followed by $k$ decreasing parts. The empty partition is also a rectair.
    
    A CRIM move removes any row or column of the Young diagram and closes the gap. Column removal is conjugation, followed by row removal and conjugation again. Under normal play, $G$ is the least nonnegative integer missing from the values of the legal followers. The empty partition has no followers and hence has value $0$.
    
    The lead-in to the conjecture prints the column parameter as $r+1$. The displayed formula and the four named cases use $r-1$, as transcribed here.
