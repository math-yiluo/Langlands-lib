# Coordinates and product measures on the groups \(U\cap wU^-w^{-1}\)

For a permutation \(w\) of `Fin r` this module studies the subgroup
\[
U_w = U\cap wU^-w^{-1}\subseteq\mathrm{GL}_r(F),
\]
the domain of the standard intertwining integral attached to \(w\)
(D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), §I.2). Here \(U\) is the upper unipotent group, \(U^-\) the lower one,
and the permutation matrix of \(w\) sends \(e_j\) to \(e_{w(j)}\). The
module gives \(U_w\) coordinates indexed by its roots, shows that left
translations and, for a length-additive product, the product map
\(U_{w_2}\times U_{w_1}\to U_{w_1w_2}\) preserve the product of
additive Haar measures in these coordinates, and identifies the
integral points.

## The group and its coordinates

`inversionUnipotent F w` is the Library's
`permutationUnipotentMinus r F w⁻¹` (module
`Langlands.Group.GL.UpperBruhatCells`): upper unipotent matrices \(g\)
with \(g_{ij}=0\) whenever \(w^{-1}(i)<w^{-1}(j)\)
(`mem_inversionUnipotent_iff`). Its entries vanish off the diagonal and
off the roots `IsInversionRoot w` of the module
`Langlands.Group.GL.InversionRoots` (`inversionUnipotent_entry_eq`,
`mem_inversionUnipotent_iff_pattern`); `InversionRoot w` is the
subtype of these roots.

`inversionCoordinates w : inversionUnipotent F w ≃ₜ (InversionRoot w → F)`
reads off the entries at the roots. It is the Library's
`patternCoordinates` for this zero pattern (module
`Langlands.AllField.Group.GL.UnipotentPatternHaar`);
`inversionCoordinates_symm_entry` gives the inverse explicitly: the
entry at a root is the prescribed coordinate, the other entries are
those of the identity matrix.

## Left translation

`inversionRootGap` is the gap \(j-i\) of a root \((i,j)\). By the
entry formula for products of upper unipotent matrices
(`upperEntryCoordinates_mul`), the \((i,j)\) entry of \(ab\) is
\(a_{ij}+b_{ij}+\sum_{i<k<j}a_{ik}b_{kj}\), and \(b_{kj}\) has gap
smaller than \(j-i\). Hence, in coordinates, left translation by
\(a\in U_w\) minus the identity depends at a root only on coordinates of
strictly smaller gap (`inversionCoordinates_mul_sub_depends`). The
Library's `HarmonicAnalysis.finiteTriangularTranslation` then gives
`inversionCoordinates_mul_measurePreserving`: for a translation-invariant
sigma-finite measure \(\mu_F\) on \(F\), left translation preserves the
product measure \(\bigotimes_{\text{roots}}\mu_F\) on the coordinates.

## Length-additive products

Assume \(\ell(w_1w_2)=\ell(w_1)+\ell(w_2)\), where \(\ell\) is
`permutationInversionCount`.

- `permutation_conj_mem_inversionUnipotent_mul`:
  \(w_1U_{w_2}w_1^{-1}\subseteq U_{w_1w_2}\); the conjugate is upper
  triangular because \(w_1\) preserves the order of the entries of each
  root of \(w_2\) (`lt_of_isInversionRoot_of_add`).
- `inversionUnipotent_le_mul`: \(U_{w_1}\subseteq U_{w_1w_2}\).
- `inversionProduct h a₂ a₁` is \(w_1a_2w_1^{-1}a_1\in U_{w_1w_2}\).
- `inversionRootSumEquiv`: the roots of \(w_1w_2\) are in bijection
  with the disjoint union of the roots of \(w_2\) (through
  \((k,l)\mapsto(w_1k,w_1l)\)) and those of \(w_1\), by
  `isInversionRoot_mul_iff`. `inversionRootAssemble` assembles
  coordinates along it, and `measurePreserving_inversionRootAssemble`
  shows that this carries the product of the two coordinate measures to
  the coordinate measure of \(U_{w_1w_2}\) (Mathlib's
  `measurePreserving_sumPiEquivProdPi_symm` and
  `measurePreserving_piCongrLeft`).
- `inversionProductShear` is the product map written as a self-map of
  the coordinates of \(U_{w_1w_2}\). At a root \(c\), the entry of
  \(w_1a_2w_1^{-1}\cdot a_1\) is the sum of the two factors' entries
  (which together recover the coordinate at \(c\),
  `leftEntry_add_rightEntry`) plus products of entries of strictly
  smaller gap, so `inversionProductShear_sub_depends` is again a
  triangularity statement.
- `inversionProduct_measurePreserving`: the product map, in
  coordinates, carries
  \(\bigl(\bigotimes_{\text{roots of }w_2}\mu_F\bigr)\otimes
  \bigl(\bigotimes_{\text{roots of }w_1}\mu_F\bigr)\) to
  \(\bigotimes_{\text{roots of }w_1w_2}\mu_F\); it composes the
  triangular-translation result with the assembly map.

This is the measure-theoretic form of the factorization
\(U_{w_1w_2}=w_1U_{w_2}w_1^{-1}\cdot U_{w_1}\), which underlies the
multiplicativity \(M(w_1w_2)=M(w_1)M(w_2)\) of intertwining operators
for length-additive products (Kazhdan and Patterson, loc. cit.,
Proposition I.2.3(a), pp. 62–63, which uses this substitution and
Fubini's theorem).

## Integral points

`upperUnipotent_inv_entry_mem`: an upper unipotent matrix with entries
in a subring \(\mathcal O\) has inverse with entries in \(\mathcal O\),
because its determinant is \(1\) and its inverse is its adjugate.
`inversionCoordinates_symm_mem_integralSubgroup_iff`: a point of \(U_w\)
lies in the Library's `GeneralLinearGroup.integralSubgroup (Fin r) O`
exactly when all its coordinates lie in \(\mathcal O\).
