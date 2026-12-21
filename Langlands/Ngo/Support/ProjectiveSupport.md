# Projective support at the minimum affine dimension

`ProjectiveSupportStatement` is a conditional reduction of Ngô, *Le
lemme fondamental pour les algèbres de Lie*, Theorem 7.2.1 and
Proposition 7.2.2, printed pp. 113–114. It uses the occurrence argument
of §7.3 and leaves the geometric input of Proposition 7.4.10 explicit.

## Family and normalization

Take a morphism `f` of separated finite type schemes over a finite
field of characteristic different from `ℓ`. Write `X` for the
geometric base, assumed irreducible of dimension `s`, and `b` for its
projection. `ProjectivePureFibrationGeometry` requires a projective
surjection with pure `d`-dimensional fibres and an action of a smooth
commutative group `P` of relative dimension `d` with affine stabilizers.
For its pullback `Q` to `X` require étale-local polarizations on the
neutral Tate fibres. These identify the radical using the affine part
of a geometric Chevalley decomposition.

The source has geometric dimension `s+d`. Assume `ConstantSelfDual`
in this dimension, including the Tate twist and shift in the Weil
category. For the unshifted arithmetic direct image `D = Rf_*1`,
the parameter `r` witnesses preservation of bounded constructibility.
The conclusion includes arithmetic purity of `D` in weight zero.

## Further hypotheses and conclusion

Assume `FilteredPerverseCohomology` for `D`, `SplitPerverseDegrees`
on its geometric pullback `A`, and ordinary vanishing above `2d` on
`A`. Choose `B = A` or any geometric retract `B` with perverse
symmetry about `s+d`. Let `T` be a simple subquotient in a perverse
degree of `B`, with closed support `Z`.

`SupportGeometryAtGeneric` asks for `SupportGeometryAt` using the
affine dimension at the generic point of `Z`. This includes the
dimension formula for `Z`, generic shifted lisse forms on this
support, and a free exterior action on a fibre of perverse summands
supported there, with generator space of dimension `2(d−δ)` and
generators lowering degree by one. Constructing this action from the
family is a separate geometric problem.

`SchemeSupportAt` gives a unique minimum `δ` of the affine dimension
on `Z` and the inequality `codim Z ≤ δ`. At equality, on an ambient
open meeting `Z` the closed pushforward of a nonzero local system on
the intersection is a direct factor of ordinary `H^{2d}(B)` there.
This conclusion fixes the support and allows the local system to
differ from the one defining `T`.

Regularity of `P` implies regularity of `Q`. If `Q` is regular the
direct factor follows unconditionally from the two inequalities, and
if the top sheaf is also lisse then `Z = X`. The weak estimate requires
no regularity. All support and summand conclusions are geometric.
