import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentData
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeLie
import Langlands.Representation.RealReductive.Regular
import Langlands.Shimura.Unitary.SimilitudePairChart
import Langlands.Shimura.PEL.HarrisNormOneHarishChandraRegular

/-!
# Harris regular semisimple points are regular in the identity component

Let `R° = (harrisSimilitude D C).identityComponent` be the identity component of the Harris
similitude group, whose group `⁰G°` is the multiplier-one group `H = ker ν`
(`harrisIdentityComponentZeroGroupEquiv`). A point `g ∈ H` whose matrices have distinct
eigenvalues at every real place (`IsRegularSemisimple D C`) is regular for `R°` in the sense of
the Weyl discriminant (`RealReductiveGroup.IsRegular`):
`isRegular_harrisIdentityComponent_of_isRegularSemisimple`.

* `isRegular_of_rootMultiplicity_le`: in any linear real reductive group, a point of the
  identity component at which the multiplicity of the eigenvalue `1` of `Ad` is minimal over
  the identity component is regular.
* `charpoly_identityComponent_adjoint`: `Ad y` has the same characteristic polynomial on the
  Lie algebras of `G⁰` and of `G`.
* `rootMultiplicity_identityComponent_adjoint`: for `y ∈ G⁰` the multiplicity of the
  eigenvalue `1` of `Ad y` on the Lie algebra of `R°` is the multiplicity of `0` for `ad` on the
  similitude factor `ℂ` plus the multiplicity of `0` for `ad (pointMatrices D C y)` in
  `∏_τ M_n(ℂ)`.
-/

noncomputable section

open Module
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.HarmonicAnalysis.UnitConjugation
open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-! ## Regularity from minimal multiplicity -/

section General

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Regularity from minimal multiplicity**: an element `x` of the identity component of `G` is
regular as soon as the multiplicity of the eigenvalue `1` of `Ad x` is at most that of `Ad y`
for every `y` in the identity component. Indeed the coefficient `D_j(y)` of `t^j` in
`det((t + 1) I - Ad y)` vanishes for `j` below that multiplicity and not at it, so the first
index occurring on the identity component is the multiplicity at `x`, where `D` is nonzero. -/
theorem isRegular_of_rootMultiplicity_le (R : RealReductiveGroup 𝔸 G) {x : G}
    (hx : x ∈ connectedComponent (1 : G))
    (hmin : ∀ y ∈ connectedComponent (1 : G),
      (R.adjoint x).toLinearMap.charpoly.rootMultiplicity 1 ≤
        (R.adjoint y).toLinearMap.charpoly.rootMultiplicity 1) :
    R.IsRegular x := by
  classical
  have hq (y : G) :
      (R.adjoint y).toLinearMap.charpoly.comp (Polynomial.X + Polynomial.C 1) ≠ 0 :=
    ((R.adjoint y).toLinearMap.charpoly_monic.comp_X_add_C (1 : ℝ)).ne_zero
  have hm (y : G) : (R.adjoint y).toLinearMap.charpoly.rootMultiplicity 1 =
      ((R.adjoint y).toLinearMap.charpoly.comp
        (Polynomial.X + Polynomial.C 1)).natTrailingDegree :=
    Polynomial.rootMultiplicity_eq_natTrailingDegree
  have key : ∀ N : ℕ, N = (R.adjoint x).toLinearMap.charpoly.rootMultiplicity 1 →
      R.weylDiscriminantCoefficients x N ≠ 0 := by
    rintro N rfl
    rw [hm x]
    exact mt Polynomial.trailingCoeff_eq_zero.mp (hq x)
  unfold RealReductiveGroup.IsRegular RealReductiveGroup.weylDiscriminant
  apply key
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨x, hx, key _ rfl⟩, fun j hj => ?_⟩
  rintro ⟨y, hy, hne⟩
  apply hne
  apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
  rw [← hm y]
  exact hj.trans_le (hmin y hy)

/-- `Ad y` on the Lie algebra of the identity component has the characteristic polynomial of
`Ad y` on the Lie algebra of `G`: the two Lie algebras are equal
(`identityComponent_lieAlgebra`) and `Ad y` is conjugation by `y` on both. -/
theorem charpoly_identityComponent_adjoint (R : RealReductiveGroup 𝔸 G)
    (y : Subgroup.connectedComponentOfOne G) :
    (R.identityComponent.adjoint y).toLinearMap.charpoly =
      (R.adjoint (y : G)).toLinearMap.charpoly := by
  have hlie := R.identityComponent_lieAlgebra
  let φ : R.identityComponent.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra :=
    { toFun := fun X => ⟨X, hlie ▸ X.2⟩
      invFun := fun X => ⟨X, hlie.symm ▸ X.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← φ.charpoly_conj]
  congr 1

end General

/-! ## The Harris identity component -/

section Harris

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "H" => ↥(multiplier σ).ker
local notation "I" => (E →+* ℝ)
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "R" => harrisSimilitude D C
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "e" => harrisIdentityComponentZeroGroupEquiv D C

variable [Module.Finite ℚ A]

private local instance : Module.Finite ℂ (HarrisLieAlgebra n I) :=
  inferInstanceAs (Module.Finite ℂ (ℂ × M))

/-- `Ad g` on the Lie algebra of `harrisSimilitude D C` has the characteristic polynomial of
`Ad g` on the Harris real Lie algebra, by the graph map `harrisSimilitudeRealLieEquiv`. -/
theorem charpoly_harrisSimilitude_adjoint (g : G) :
    ((R).adjoint g).toLinearMap.charpoly = (D.realAdjoint g).charpoly := by
  let φ := (harrisSimilitudeRealLieEquiv D C).toLinearEquiv
  rw [← φ.charpoly_conj (D.realAdjoint g)]
  congr 1
  refine LinearMap.ext fun X => ?_
  rw [LinearEquiv.conj_apply_apply]
  change _ = harrisSimilitudeRealLieEquiv D C
    (D.realAdjoint g ((harrisSimilitudeRealLieEquiv D C).symm X))
  rw [harrisSimilitudeRealLieEquiv_realAdjoint, LieEquiv.apply_symm_apply]
  rfl

/-- The multiplicity of the eigenvalue `1` of `Ad g` on the Harris real Lie algebra is that of
the conjugation `harrisAd` by the matrices of `g` on the complex chart `ℂ × ∏_τ M_n(ℂ)`: the
characteristic polynomial does not change under extension of scalars to `ℂ`, and the chart
`complexLieChartEquiv` intertwines the complexified adjoint action with `harrisAd`
(`complexLieChartEquiv_complexAdjoint`). -/
theorem rootMultiplicity_realAdjoint (g : G) :
    (D.realAdjoint g).charpoly.rootMultiplicity 1 =
      (harrisAd n I C.distinguished (C.realSimilitudesEquiv D.totallyRealBasis g)).charpoly.rootMultiplicity
        1 := by
  rw [Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective, map_one,
    ← LinearMap.charpoly_baseChange]
  let φ := (D.complexLieChartEquiv C).toLinearEquiv
  rw [← φ.charpoly_conj ((D.realAdjoint g).baseChange ℂ)]
  congr 2
  refine LinearMap.ext fun x => ?_
  rw [LinearEquiv.conj_apply_apply]
  change D.complexLieChartEquiv C (D.complexAdjoint g ((D.complexLieChartEquiv C).symm x)) = _
  rw [D.complexLieChartEquiv_complexAdjoint C g, LieEquiv.apply_symm_apply]

omit [NumberField.IsTotallyReal E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] in
/-- On `ℂ × ∏_τ M_n(ℂ)`, `ad (c, X)` is the product of `ad c` and `ad X`, so the multiplicities
of the eigenvalue `0` add over the two factors. -/
theorem natTrailingDegree_charpoly_adjointEndomorphism_harrisLieAlgebra
    (x : HarrisLieAlgebra n I) :
    (adjointEndomorphism ℂ x).charpoly.natTrailingDegree =
      (adjointEndomorphism ℂ x.factor).charpoly.natTrailingDegree +
        (adjointEndomorphism ℂ x.matrices).charpoly.natTrailingDegree := by
  let ψ : HarrisLieAlgebra n I ≃ₗ[ℂ] ℂ × M :=
    { toFun := fun x => (x.factor, x.matrices)
      invFun := fun p => HarrisLieAlgebra.mk p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← ψ.charpoly_conj (adjointEndomorphism ℂ x)]
  have h : ψ.conj (adjointEndomorphism ℂ x) =
      (adjointEndomorphism ℂ x.factor).prodMap (adjointEndomorphism ℂ x.matrices) := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;> rfl
  rw [h, LinearMap.charpoly_prodMap,
    Polynomial.natTrailingDegree_mul (LinearMap.charpoly_monic _).ne_zero
      (LinearMap.charpoly_monic _).ne_zero]

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A] in
/-- The multiplicity of the eigenvalue `1` of the conjugation `harrisAd` by a real similitude is
the multiplicity of the eigenvalue `0` of `ad` of the unit `(1, u)` of `ℂ × ∏_τ M_n(ℂ)`
(`maxGenEigenspace_conj_one_eq`). -/
theorem rootMultiplicity_harrisAd (h : HarrisRealGroup n I C.distinguished) :
    (harrisAd n I C.distinguished h).charpoly.rootMultiplicity 1 =
      (adjointEndomorphism ℂ
        (harrisLieUnit n I C.distinguished h : HarrisLieAlgebra n I)).charpoly.natTrailingDegree := by
  let U := harrisLieUnit n I C.distinguished h
  rw [← LinearMap.finrank_maxGenEigenspace_eq,
    show harrisAd n I C.distinguished h =
      LinearMap.mulLeft ℂ (U : HarrisLieAlgebra n I) ∘ₗ
        LinearMap.mulRight ℂ (↑U⁻¹ : HarrisLieAlgebra n I) from rfl,
    maxGenEigenspace_conj_one_eq U.mul_inv U.inv_mul, LinearMap.finrank_maxGenEigenspace_zero_eq]

/-- **The multiplicity of the eigenvalue `1` of `Ad y` on `R°`** is a constant, the multiplicity
of `0` for `ad` on the similitude factor `ℂ`, plus the multiplicity of `0` for `ad` of the matrix
tuple `pointMatrices D C y` in `∏_τ M_n(ℂ)`. -/
theorem rootMultiplicity_identityComponent_adjoint (y : Subgroup.connectedComponentOfOne G) :
    ((R°).adjoint y).toLinearMap.charpoly.rootMultiplicity 1 =
      (adjointEndomorphism ℂ (1 : ℂ)).charpoly.natTrailingDegree +
        (adjointEndomorphism ℂ (pointMatrices D C (y : G))).charpoly.natTrailingDegree := by
  rw [charpoly_identityComponent_adjoint, charpoly_harrisSimilitude_adjoint,
    rootMultiplicity_realAdjoint, rootMultiplicity_harrisAd,
    natTrailingDegree_charpoly_adjointEndomorphism_harrisLieAlgebra]
  rfl

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
/-- A real point with multiplier one is its own norm-one representative. -/
theorem normalized_val_eq_of_mem_ker (g : H) : (normalized σ g.val).val = g.val := by
  have hscale : scale σ g.val = 1 := by
    apply Units.ext
    change Real.sqrt |((multiplier σ g.val : ℝˣ) : ℝ)| = 1
    rw [show multiplier σ g.val = 1 from g.2, Units.val_one, abs_one, Real.sqrt_one]
  change (scalarPoint σ (scale σ g.val))⁻¹ * g.val = g.val
  rw [hscale, map_one, inv_one, one_mul]

/-- **Harris regular semisimple points are regular in `R°`**: if the matrices of `g ∈ H` have
distinct eigenvalues at every real place, then `g`, as a point of `⁰G° ≃ H`, is regular for the
identity component `R° = (harrisSimilitude D C).identityComponent`. The multiplicity of `0` for
`ad` of its matrix tuple is the rank of `∏_τ M_n(ℂ)`
(`natTrailingDegree_adjoint_normalized`), the least possible value (`lieAlgebraRank_le`). -/
theorem isRegular_harrisIdentityComponent_of_isRegularSemisimple {g : H}
    (hg : IsRegularSemisimple D C g.val) :
    (R°).IsRegular (((e).symm g : (R°).zeroGroup) : Subgroup.connectedComponentOfOne G) := by
  have : PreconnectedSpace (Subgroup.connectedComponentOfOne G) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
  have hcc (y : Subgroup.connectedComponentOfOne G) : y ∈ connectedComponent 1 :=
    isPreconnected_univ.subset_connectedComponent (Set.mem_univ _) (Set.mem_univ y)
  refine isRegular_of_rootMultiplicity_le (R°) (hcc _) fun y _ => ?_
  rw [rootMultiplicity_identityComponent_adjoint, rootMultiplicity_identityComponent_adjoint]
  apply Nat.add_le_add_left
  have hrank := natTrailingDegree_adjoint_normalized D C hg
  have hreal : normOneMatrixRealization D C (normalized σ g.val) = pointMatrices D C g.val := by
    change pointMatrices D C (normalized σ g.val).val = _
    rw [normalized_val_eq_of_mem_ker D g]
  rw [hreal] at hrank
  change (adjointEndomorphism ℂ (pointMatrices D C g.val)).charpoly.natTrailingDegree ≤ _
  rw [hrank]
  exact lieAlgebraRank_le ℂ _

end Harris

end Langlands.RealReductive.Bridge
