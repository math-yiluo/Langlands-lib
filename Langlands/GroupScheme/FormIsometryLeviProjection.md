# The Levi projection of a block parabolic subgroup of an isometry group scheme

The module `Langlands.GroupScheme.FormIsometry` cuts the block parabolic, block Levi and
block unipotent subgroup schemes for weights `e : n → ℤ` out of the isometry group scheme
`groupScheme J sl` of a Gram matrix `J` (with the determinant cut when `sl` holds). This
module shows that, for weights compatible with the form, these block subgroup schemes are the
dynamic subgroups `P(λ)` and `Z(λ)` of a cocharacter `λ` of the isometry group scheme. It then
defines the Levi projection `parabolic J sl e ⟶ levi J sl e` as the limit at zero of
conjugation by `λ`, proves that it is a retraction of the Levi inclusion, and computes it on
points as the block diagonal part of a matrix.

This is the group-scheme form of the decomposition `P = M N` of a parabolic subgroup of a
classical group into its Levi subgroup and its unipotent radical (as in J. Arthur, *The
endoscopic classification of representations: orthogonal and symplectic groups*, §1.2 and
§2.3), for the standard parabolic subgroups attached to a diagonal cocharacter. The Levi
projection is the map `P → M` along `N`; it is the map that intertwining operators for
parabolically induced representations need.

## Compatible weights and the cocharacter

- `IsFormWeight J sl e` says that `e i + e j = 0` whenever `J i j ≠ 0`, and that
  `∑ i, e i = 0` when `sl` holds.
- `diagonalUnits_mem_subgroup`: for compatible weights, the diagonal matrix
  `diag(t ^ e i)` is an isometry of `J` over every `R`-algebra `A` and for every unit `t` of
  `A`. The entries of `diag(t ^ e i)ᵀ J diag(t ^ e i)` are `t ^ (e i + e j) J i j`, which is
  `J i j`, and the determinant is `t ^ (∑ i, e i)`.
- `cocharacter he : Gm ⟶ groupScheme J sl` is the diagonal cocharacter
  `GeneralLinear.diagonalCocharacter n R e` of `GL_n` factored through the closed inclusion
  `inclusion J sl` (by `IsRepresentedBy.liftOfLE` and the previous point), and
  `cocharacter_comp_inclusion` records the factorization.
- `isEquivariant_inclusion`: the inclusion into `GL_n` intertwines conjugation along the two
  cocharacters (the automorphic actions `AutomorphicAction.cocharacterAction`).

## The block subgroup schemes as preimages

These statements hold on every test scheme `T` over `Spec R`, not only on affine ones. They
use only the cut construction; no hypothesis on `e` is needed.

- `range_parabolicHom`: the image of `parabolicHom J sl e` is the preimage, under
  `inclusion J sl`, of the block parabolic subgroup functor `blockParabolic n R e` of `GL_n`.
- `range_leviHom`: the image of `leviHom J sl e` in the parabolic is the preimage of the
  block Levi subgroup functor `blockLevi n R e` under the composite inclusion into `GL_n`.
- `range_leviHom_comp_parabolicHom`: the image of the composite inclusion
  `leviHom J sl e ≫ parabolicHom J sl e` of the Levi into the isometry group scheme is the
  preimage of `blockLevi n R e`. A point whose matrix is block diagonal is block upper
  triangular, so it lies in the parabolic first and then in the Levi.

## Dynamic description and the Levi projection

- `isRepresentedBy_parabolic he`: the dynamic parabolic `Dynamic.parabolic (cocharacter he)`
  is represented by `parabolicHom J sl e`. The proof uses that for the closed subgroup
  `inclusion J sl` the dynamic parabolic is the preimage of the dynamic parabolic of the
  composite cocharacter (`Dynamic.parabolic_eq_comap_of_isClosedSubgroup`), that the
  composite is the diagonal cocharacter of `GL_n`, whose dynamic parabolic is the block
  parabolic (`GeneralLinear.parabolic_diagonalCocharacter`), and `range_parabolicHom`.
- `isRepresentedBy_levi he`: in the same way, with the centralizer lemmas
  (`Dynamic.centralizer_eq_comap_of_isClosedSubgroup`,
  `GeneralLinear.centralizer_diagonalCocharacter`), the dynamic centralizer
  `Dynamic.centralizer (cocharacter he)` is represented by the composite inclusion of the
  Levi.
- `leviProjection he : parabolic J sl e ⟶ levi J sl e` is the limit homomorphism
  `Dynamic.limitGroupHom` for these two representations: on points, the limit at zero of
  `t ↦ λ(t) g λ(t)⁻¹`.
- `leviHom_comp_leviProjection he`: `leviHom J sl e ≫ leviProjection he = 𝟙`. The
  inclusion of the centralizer into the parabolic given by the dynamic theory
  (`Dynamic.centralizerToParabolic`) is `leviHom J sl e`, because both become the same map
  after the monomorphism `parabolicHom J sl e`; then
  `Dynamic.centralizerToParabolic_comp_limitGroupHom` applies.
- `pointsEquiv_leviProjection he x`: for a point `x` of the parabolic over any test scheme
  `T`, its matrix in `GL_n(Γ(T))` is block upper triangular, and the matrix of the point
  `leviProjection he` of `x` (viewed in `GL_n`) is its block diagonal part
  `blockLeviProjection Γ(T.left, ⊤) e`. The proof pushes the limit at zero along the
  inclusion into `GL_n` (`Dynamic.HasLimit.comp_hom`) and uses the description of the limits
  of the diagonal cocharacter of `GL_n`
  (`GeneralLinear.hasLimit_diagonalCocharacter_iff`).

The instances `mono_parabolicHom`, `mono_leviHom` and `mono_leviHom_comp_parabolicHom` record
that these closed inclusions are monomorphisms.

## Provenance

The module is internal. It combines the cut subgroup schemes of
`Langlands.GroupScheme.FormIsometry` with the published dynamic theory of cocharacters
(`Langlands.GroupScheme.Dynamic`) and its computation for the diagonal cocharacters of
`GL_n`. No literature theorem is invoked.
