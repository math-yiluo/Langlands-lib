# Algebraic sections of an analytic algebra with an algebraic atlas

Let `G : AlgebraicAlgebraAtlas s` be an algebraic atlas of a finite locally
free analytic algebra `s : complexHolomorphicSheaf R ⟶ A`, as defined in
`ProperGAGAFrameCoordinates`. This module defines, for every algebraic open
`U` of `R`, the ring of *algebraic sections* of `A` over the complex locus of
`U`. It then shows that on affine opens these rings form a quasi-coherent
algebra: the sections over a basic open are a localization. This is the
algebra whose relative spectrum is the algebraization.

## Algebraic sections

- `IsAlgebraicSection U σ`: a section `σ` of `A` over
  `complexZariskiOpen R U` is algebraic if, for every open `opens a` of the
  atlas, its restriction to `U ⊓ opens a` is a combination of `frame a` whose
  coefficients are analytifications of regular functions on `U ⊓ opens a`.
- `algebraicSections U` is the subring of algebraic sections. It is closed
  under products because the structure constants `mulCoeff` are regular, and
  it contains `1` because the unit coordinates `unitCoeff` are regular
  (`frame_mul_restrict`, `one_restrict`).
- `algebraicSectionsPresheaf` is the presheaf of these subrings on the opens
  of `R.left`, with restriction from `A` (`isAlgebraicSection_restrict`).
  `algebraicSectionsScalar` is the map from the structure sheaf of `R.left`
  sending a regular function `f` to `s(f^an)` (`isAlgebraicSection_scalar`).

## Coordinates in a frame of the atlas

- `combination_restrict`, `combination_regular_zero`, `_mul` and `_sub`
  handle regular combinations of `frame a` under restriction, scalar
  multiplication and subtraction.
- `combination_change_frame`: a regular combination of `frame b` on an open
  inside `opens a ⊓ opens b` is a regular combination of `frame a`. The new
  coefficients come from the transition matrices.
- `isAlgebraicSection_combination`: a regular combination of `frame a` on an
  open inside `opens a` is an algebraic section.
- `complexZariskiOpen_le_iSup`, `eq_of_restrict_atlas` and `exists_glue`
  apply the sheaf property of `A` to the cover of the complex locus of `U` by
  the complex loci of the `U ⊓ opens a`.
- `combination_injective` (smooth `R`): coordinates of a regular combination
  are unique. Uniqueness holds for the holomorphic coordinates, and
  analytification is injective (`complexAnalytification_injective`).

## Localization on affine opens

Let `U` be an affine open and `f` a regular function on `U`. Since a proper
scheme is separated, `U ⊓ opens a` is affine
(`isAffineHom_diagonal_terminal`).

- `exists_numerators`: for an affine open `T` and `g ∈ Γ(T)`, finitely many
  regular functions on the basic open `D(g)` become restrictions of regular
  functions on `T` after multiplication by `g^N`, for every large `N`.
- `exists_pow_mul_eq_zero_of_combination`: if a regular combination of
  `frame a` vanishes on a basic open `D(g)`, a power of `g` kills its
  coefficients.
- `exists_pow_scalar_mul_eq_zero`: an algebraic section over `U` that vanishes
  on `D(f)` is killed by a power of `s(f^an)`. The proof applies
  `exists_pow_mul_eq_zero_of_combination` on each affine `U ⊓ opens a` and
  takes the largest of the finitely many exponents.
- `exists_pow_mul_eq_restrict`: for an algebraic section `σ` over `D(f)`,
  some `σ · s(f^an)^N` is the restriction of an algebraic section over `U`.
  On each `U ⊓ opens a`, numerators of the coordinates are found by
  `exists_numerators` with a common exponent. The resulting local algebraic
  sections agree on `D(f)` within each overlap, so they agree on the whole
  overlap after a further power of `f`, by `exists_pow_scalar_mul_eq_zero`
  on the affine open `U ⊓ opens a ⊓ opens b`. They then glue by
  `exists_glue`.
- `affineSections` and `affineScalar` restrict the algebraic sections and
  their structure map to the small affine Zariski site.
- `coequifibered_affineScalar`: for every affine open `U` and every `f`, the
  restriction from the algebraic sections over `U` to those over `D(f)` is a
  localization away from the image of `f`, checked with
  `IsLocalization.Away.mk`. The image of `f` becomes a unit over `D(f)`, the
  surjectivity condition is `exists_pow_mul_eq_restrict`, and the kernel
  condition is `exists_pow_scalar_mul_eq_zero`.

## Sources

The construction starts from the conclusion of essential surjectivity
(Serre, GAGA, n° 12, Théorème 3; SGA 1, Exposé XII, Théorème 4.4), here
encoded by an algebraic frame atlas; it does not follow the proof of that
theorem. A finite locally free analytic algebra comes from a locally free
algebraic sheaf `F` of algebras, and `F` is recovered from its local frames. Here `F(U)` is
realised directly as a subring of `A(U^an)`, so that the comparison map
`F(U) → A(U^an)` is the inclusion.
