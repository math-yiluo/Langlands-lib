# A split torus in `SU(B, τ)` from a hyperbolic idempotent

Module `Langlands.GroupScheme.Examples.UnitaryAlgebraHyperbolicTorus`, namespace
`Langlands.GroupScheme.UnitaryAlgebra`.

Let `B` be a central simple algebra over a field `E` with an involution `τ` over a subfield
`F` of `E`. If `B` contains an idempotent `e` with `τ e = 1 - e` and a unit `P` with
`P e = (1 - e) P`, then `t ↦ t e + t⁻¹ (1 - e)` is a nontrivial homomorphism from the
multiplicative group into the special unitary group scheme `SU(B, τ)`. In particular
`SU(B, τ)` is not anisotropic. This is the algebra form of the classical fact that a
hyperbolic involution has isotropic special unitary group: the idempotent `e` cuts out a
`τ`-isotropic right ideal `eB`, and its complement `(1 - e)B` is a dual one.

## Setting

`F` and `E` are fields in one universe `u`, and `B` is an `E`-algebra and `F`-algebra with
`IsScalarTower F E B`, `FiniteDimensional E B`, `Algebra.IsCentral E B`, `IsSimpleRing B`,
`FiniteDimensional F E` and `FiniteDimensional F B`, the hypotheses of `groupScheme E τ`
(module `Langlands.GroupScheme.Examples.UnitaryAlgebraGroupScheme`). Here
`τ : Quaternionic.FirstKindInvolution F B` is an `F`-linear anti-multiplicative involution,
and `groupScheme E τ` is the closed subgroup scheme of the unit group scheme
`FiniteAlgebraUnits.groupScheme (IsometryCut.unitsBasis F B)` of `B` whose points over `R` are
`specialUnitaryPoints E τ R`: the units `u` of `R ⊗_F B` with `u τ_R(u) = 1` and relative
reduced norm `relativeNorm F E B R u = 1` (module
`Langlands.Algebra.CentralSimple.UnitaryPoints`). The hypotheses on `e` and `P` are
`he : e * e = e`, `hτe : τ e = 1 - e` and `hP : P * e = (1 - e) * P`.

## Statements

- `mul_one_sub_self_of_idempotent`, `one_sub_mul_self_of_idempotent`,
  `one_sub_mul_one_sub_of_idempotent`: in a ring, an idempotent `e` satisfies
  `e (1 - e) = 0`, `(1 - e) e = 0` and `(1 - e)(1 - e) = 1 - e`.
- `idempotentScalingValue_eq_smul`: over a commutative `F`-algebra `R` and for `t ∈ Rˣ`, the
  Library's scaling value `FiniteAlgebraUnits.idempotentScalingValue e (1 - e) R t`
  (module `Langlands.GroupScheme.FiniteAlgebraIdempotentTorus`) equals
  `t • (1 ⊗ e) + t⁻¹ • (1 ⊗ (1 - e))`. This needs no hypothesis on `e`.
- `idempotentScalingValue_mul_baseChange`: if `e` is idempotent and `τ e = 1 - e`, this value
  `u` satisfies `u * τ_R(u) = 1`.
- `exists_idempotentScalingValue_eq_commutator`: if `e` is idempotent and
  `P e = (1 - e) P`, then the value is a commutator `a Q a⁻¹ Q⁻¹` of units of `R ⊗_F B`.
- `idempotentScalingUnits_mem`: under `he`, `hτe` and `hP`, the scaling unit lies in
  `specialUnitaryPoints E τ R`.
- `idempotentUnitTorus he` (def): the Library's homomorphism
  `FiniteAlgebraUnits.idempotentScalingHom` for the orthogonal idempotents `e` and `1 - e`,
  from the multiplicative group `Gm` over `Spec F` to the unit group scheme of `B`.
- `exists_affinePoint_of_mem`: a unit `u` of `R ⊗_F B` in `specialUnitaryPoints E τ R` is the
  image of an affine point of `groupScheme E τ` under the closed inclusion
  `Corepresented.cutHom (isCutOutBy E τ)`.
- `exists_hyperbolicTorus`: for infinite `F`, under `he`, `hτe` and `hP`, there is a
  homomorphism `f : Gm ⟶ groupScheme E τ` with
  `f ≫ Corepresented.cutHom (isCutOutBy E τ) = idempotentUnitTorus he`.
- `idempotentUnitTorus_ne_zero`: for infinite `F`, under `he` and `hτe`, the homomorphism
  `idempotentUnitTorus he` is not the trivial one.
- `exists_ne_zero_hom_gm`: for infinite `F`, under `he`, `hτe` and `hP`, there is a nonzero
  homomorphism `Gm ⟶ groupScheme E τ`.
- `not_isAnisotropic_of_idempotent`: for infinite `F`, under `he`, `hτe` and `hP`, the group
  scheme `groupScheme E τ` is not `IsAnisotropic`.

## Proofs

Write `p = 1 ⊗ e` and `q = 1 ⊗ (1 - e)` in `R ⊗_F B`. They are orthogonal idempotents with
`p + q = 1`, and the base change of `τ` exchanges them because `τ e = 1 - e`. Hence
`u = t p + t⁻¹ q` satisfies `u τ_R(u) = (t p + t⁻¹ q)(t q + t⁻¹ p) = p + q = 1`.

For the reduced norm, put `a = t p + q`, a unit with inverse `t⁻¹ p + q`, and let `Q = 1 ⊗ P`.
From `P e = (1 - e) P` one gets `Q p = q Q`, and subtracting this from `Q (p + q) = (p + q) Q`
gives `Q q = p Q`. Then `Q a⁻¹ Q⁻¹ = t⁻¹ q + p`, and
`a Q a⁻¹ Q⁻¹ = (t p + q)(t⁻¹ q + p) = t p + t⁻¹ q = u`. Since `relativeNorm F E B R` is a
monoid homomorphism to a commutative group, it kills commutators, so `relativeNorm u = 1`.

The lift of points uses the corepresentation of `groupScheme E τ` as the cut of the unit
group scheme by `isCutOutBy E τ` (`Corepresented.cutCorepresentableBy`) and the formula
`Corepresented.groupSchemeMap_affinePoints` for the inclusion on affine points.

For the factorization, the Library's rational-point detection on split tori
(`IsSplitTorus.exists_factor_of_kpoints` applied to `isSplitTorus_gm`, for infinite `F`)
reduces to `F`-points: the `F`-point of `Gm` given by `t` maps to the scaling unit with
coefficients in `F`, which lies in `specialUnitaryPoints E τ F` and therefore lifts to an
`F`-point of `groupScheme E τ` by the previous step. The comparison
`GaloisPointComparison.rationalCoeffEquiv` between rational points and coefficient points
translates between the two descriptions. The factor `l` is a monoid morphism because the
inclusion is a monomorphism and the composite `idempotentUnitTorus he` is one; this gives `f`.

For nontriviality, choose `t ∈ F` with `t ≠ 0, 1` (possible since `F` is infinite). If
`idempotentUnitTorus he` were trivial, the scaling unit `t e + t⁻¹ (1 - e)` with coefficients
in `F` would be `1`; multiplying by `e` on the left gives `t e = e`, so `e = 0`. Then
`τ e = 1 - e` gives `0 = 1` in `B`, which is impossible because `B` is a simple ring. A
nonzero homomorphism from `Gm` to `groupScheme E τ` follows, since `f` composed with the
inclusion is `idempotentUnitTorus he`. An anisotropic group scheme receives only the trivial
homomorphism from a split torus (`IsAnisotropic.hom_eq_zero_of_isSplitTorus`), so
`groupScheme E τ` is not anisotropic.
