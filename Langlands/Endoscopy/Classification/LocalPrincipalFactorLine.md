# Principal transfer factors along a split cocharacter

`FactorLineStatement` isolates the scalar in `Row.Along` for the central
families of `LocalPrincipalFamily`. This is an internal comparison for the
Jacquet calculation in Xu, Appendix A. It uses the ratio in
`SimultaneousTransfer.Factors` and the realization of row coefficients
specified by `NormRowsStatement`. Both endpoint rows use the same matching
datum, including the factor normalization and the constant `twistRoot`.

For a scalar $b\in F^\times$ and each old and new source representative,
take the corresponding rational matches $x,y$. The hypothesis
`CentralParameter.Compares` has two parts.

* A `RootLine` gives common `TwistedTransferFactor.RestrictedRoots` and
  χ-data trivial on asymmetric roots. Via bijections with the Galois
  orbits and embeddings of the term fields in the splitting field, the
  two products use the same type flags, dual norms, $a$-data and characters.
  The norm of $\alpha$ changes from $z_\alpha$ to
  $z_\alpha b^{m_\alpha}$. The integer weights are Galois invariant and
  odd under negation, as for a rational cocharacter on the root norms.
  Thus any symmetric orbit has weight zero. Every other orbit has trivial
  character on its root field.
* The joint pairing term for $(y,x)$ receives a map from the point complex
  of the split multiplicative group. The geometric representative is the
  image of $b$ up to a boundary. The adjoint map takes the dual cycle to
  a fixed continuous Weil character. Its pairing on rational points is
  assumed continuous. The split dual action is trivial, so boundaries in
  this parameter complex are trivial.

The conclusion gives one locally constant multiplicative character $\chi$
with $T.\mathrm{factor}(e(i))=\chi(b)R.\mathrm{factor}(i)$ for all source
entries and all such comparisons. Its value is the **inverse** pairing,
as in `PairingTerm.deltaImp`. The discriminant is handled separately in
`Descent.Along`. The theorem assumes the root identifications and the
adjoint maps for the actual matching factors. It neither constructs these
from a principal datum nor requires regularity at intermediate scalars.
