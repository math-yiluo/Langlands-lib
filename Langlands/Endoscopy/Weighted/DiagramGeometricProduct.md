# The explicit product for a geometric torsion point

Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.2.2, p. 30 and pp. 32–33, use the root fields and
a product over Galois orbits of indivisible restricted roots. The
calculation here extends `DiagramRootProduct` to the case where only
the evaluations of the torsion point descend to those fields.

For a diagram chart \(R\) and a rational point \(g\) of its torus,
`RootShift` records two families \(z_i,y_i\) in the individual fields.
The \(z_i\) have a common positive exponent prime to the residue
characteristic \(p\), and \(y_i=z_i R_i(g)\), with \(R_i\) the norm
character. The definition does not assert that arbitrary such families
come from a common geometric point.

Use `DiagramTransferRoots` with characters extended by zero and
denominators \(a_i,b_i\). In characteristic zero let \(m_i\) be the
orbit multiplier at \(z_i\) and \(x_i\) the differential of the norm
character at \(X\). Then `lieValue` is \(x_i/m_i\), and `linear_eq`
rewrites the linear product with denominators \(m_i b_i\) as
\[
  L(X)=\prod_{i\ \mathrm{active\ at}\ z_i}\chi_i((x_i/m_i)/b_i).
\]
`leading` is the root constant computed with \(z_i\) and \(m_i b_i\).

For the analytic assertions take a nonarchimedean local field of
characteristic zero with \(p>2\), a complete ultrametric finite
extension with continuous structure map, and an affine torus split
there. Assume `TorusExponentialStatement` and `WaldspurgerGroupBound`
for the torus. For topologically nilpotent \(X\) with exponential \(g\),
`rootField_exponential` gives \(y_i=z_i\exp(x_i)\) in the required
disks. With tame characters, `corrected_eq` applies
`correctedDeltaII_factor` to obtain `leading` times \(L(X)\) for the
corrected explicit factor. Under regularity of each \(y_i\) for its
factor, `lieProduct_ne_zero` follows because each active differential
is nonzero. This last implication needs no tameness.

With both tameness and regularity, `absolute_eq` uses
`mwAbsolute_corrected` for the absolute factor of I.6.3(13) without
the discriminant. It retains the type three correction accompanying
the division by two in Waldspurger's *Errata*, §2, as well as
\(\lambda_1^{-1}\lambda_Z\langle t,Z\rangle^{-1}\) for the supplied
pairing, pinned and Weil representatives and character values.

If \(p\) does not divide the twist period, both denominator families
have norm one and each character is trivial on norm-one elements,
`normalization` proves that `leading` and the type three correction are
both one. Indeed, the multipliers divide the period and two is a unit.
This calculation is independent of \(X\) and of the implicit pairing.
