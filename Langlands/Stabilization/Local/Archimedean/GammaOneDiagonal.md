# Isolating diagonal products

`GammaOneDiagonalStatement` is a finite sum lemma for the separation
argument in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, IX.5.15, printed pp. 1087–1091. After (4) the authors
vary real parts to eliminate terms according to the last nonzero
coordinate in (6), then use the denominators to distinguish forms. The
lemma gives an alternative calculation with simultaneous sign choices
and a single limit of directions.

Let \(A\) be a finite set of labels for complex linear forms \(f_a\)
and \(B\) a family of \(n\)-element subsets of \(A\). In the ordered
directions \(E_0,\ldots,E_{n-1}\), each form has a last nonzero coordinate
\(r(a)\), so \(f_a(E_{r(a)})\ne0\) and all later evaluations vanish.
Suppose for all sign choices \(\sigma_i=\pm1\) (`gammaChoice`) and all
\(\mu\) avoiding every kernel that

\[
 \sum_{b\in B}c_b\prod_{a\in b}
    w_a\sigma_{r(a)}f_a(\mu)^{-1}=0.
\]

Then

\[
 \sum_{b\in B\ \mathrm{diagonal}} c_b\prod_{a\in b}
    w_a f_a(E_{r(a)})^{-1}=0.
\]

`GammaDiagonal` means the last indices cover all coordinates and every
evaluation at a different coordinate vanishes. No basis assumption on
\(E\) is necessary. The first identity is the form of (4) when one
can prescribe signs of the dominant coordinates while preserving the
two-periodic factors in the residues. The construction of evaluation
points with that property is separate from this implication.
