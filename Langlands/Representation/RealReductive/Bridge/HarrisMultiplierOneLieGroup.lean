import Langlands.Geometry.Manifold.SmoothGroupHomLie
import Langlands.Shimura.PEL.HarrisNormOneHarishChandraClass
import Langlands.Shimura.PEL.HarrisNormOneHarishChandraRegular
import Langlands.Shimura.PEL.HarrisSignedNormOneChart

/-! # The multiplier-one Harris Lie group -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Algebra NormedSpace NumberField Set TopologicalSpace
open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct Topology

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Geometry.Manifold
open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.Shimura.AlgebraInvolution

section OpenSubtype

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [TopologicalSpace X] (I : ModelWithCorners ℝ V X)
  {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

private theorem hasMFDerivAt_openSubtype_val (O : Opens M) (x : O) :
    HasMFDerivAt I I (Subtype.val : O → M) x (ContinuousLinearMap.id ℝ V) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hcharts :
      ∀ᶠ y in 𝓝[range I] extChartAt I x x,
        (extChartAt I x.val ∘ Subtype.val ∘ (extChartAt I x).symm) y = y := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with y hy
    change extChartAt I x ((extChartAt I x).symm y) = y
    exact (extChartAt I x).right_inv hy
  apply HasFDerivWithinAt.congr_of_eventuallyEq (hasFDerivWithinAt_id _ _) hcharts
  change extChartAt I x ((extChartAt I x).symm (extChartAt I x x)) = extChartAt I x x
  exact (extChartAt I x).right_inv ((extChartAt I x).map_source (mem_extChartAt_source x))

end OpenSubtype

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne σ)
local notation "G₀" => ↥(normOneUnitary σ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)

private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne σ
private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

private def multiplierOneOpen : Opens G₁ :=
  ⟨normOneUnitary σ, isOpen_normOneUnitary σ⟩

/-- The multiplier-one group inherits the charts of the full norm-one group. -/
@[implicit_reducible]
def normOneUnitaryChartedSpace : ChartedSpace ↥𝔧 G₀ :=
  inferInstanceAs (ChartedSpace ↥𝔧 (multiplierOneOpen D))

private local instance : ChartedSpace ↥𝔧 G₀ := normOneUnitaryChartedSpace D C

/-- Inclusion of the multiplier-one group into the norm-one group is smooth. -/
theorem contMDiff_normOneUnitary_subtype :
    ContMDiff I₁ I₁ ∞ ((normOneUnitary σ).subtype : G₀ → G₁) :=
  contMDiff_subtype_val (U := multiplierOneOpen D)

/-- The inherited charts make the multiplier-one group a real Lie group. -/
theorem normOneUnitaryLieGroup : LieGroup I₁ ∞ G₀ where
  toIsManifold := inferInstanceAs (IsManifold I₁ ∞ (multiplierOneOpen D))
  contMDiff_mul := by
    apply (ContMDiff.subtypeVal_comp_iff (multiplierOneOpen D)
      ((fun p : G₀ × G₀ => p.1 * p.2) : G₀ × G₀ → G₀)).mp
    exact ((contMDiff_normOneUnitary_subtype D C).comp contMDiff_fst).mul
      ((contMDiff_normOneUnitary_subtype D C).comp contMDiff_snd)
  contMDiff_inv := by
    apply (ContMDiff.subtypeVal_comp_iff (multiplierOneOpen D)
      ((fun g : G₀ => g⁻¹) : G₀ → G₀)).mp
    exact (contMDiff_normOneUnitary_subtype D C).inv

private local instance : LieGroup I₁ ∞ G₀ := normOneUnitaryLieGroup D C
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₀ := LieGroup.of_le (n := ∞) (by simp)
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₁ := LieGroup.of_le (n := ∞) (by simp)

private theorem mfderiv_multiplierOneVal (x : G₀) :
    mfderiv I₁ I₁ (normOneUnitary σ).subtype x = ContinuousLinearMap.id ℝ ↥𝔧 :=
  (hasMFDerivAt_openSubtype_val I₁ (multiplierOneOpen D) x).mfderiv

private def multiplierOneTangentEquiv : GroupLieAlgebra I₁ G₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra I₁ G₁ :=
  { LinearEquiv.refl ℝ ↥𝔧 with
    map_lie' := by
      intro X Y
      have h := groupHomTangent_lie_of_separating I₁ I₁ (normOneUnitary σ).subtype
        (contMDiff_normOneUnitary_subtype D C) (eq_zero_of_forall_mvfderiv_eq_zero I₁ (1 : G₁)) X Y
      simp only [groupHomTangent, mfderiv_multiplierOneVal D C] at h
      exact h }

private theorem groupTangentConjugation_multiplierOne (g : G₀) :
    groupTangentConjugation I₁ g = groupTangentConjugation I₁ g.val := by
  let i := (normOneUnitary σ).subtype
  let c₀ (x : G₀) := g * x * g⁻¹
  let c₁ (x : G₁) := i g * x * (i g)⁻¹
  have hi := (contMDiff_normOneUnitary_subtype D C).mdifferentiable (by simp)
  have hc₀ : ContMDiff I₁ I₁ ∞ c₀ := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hc₁ : ContMDiff I₁ I₁ ∞ c₁ := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hcomm : (i ∘ c₀ : G₀ → G₁) = c₁ ∘ i := rfl
  have h : mfderiv I₁ I₁ (i ∘ c₀ : G₀ → G₁) 1 =
      mfderiv I₁ I₁ (c₁ ∘ i : G₀ → G₁) 1 := by rw [hcomm]
  rw [mfderiv_comp_of_eq (hi 1) (hc₀.mdifferentiableAt (by simp)) (by simp [c₀]),
    mfderiv_comp_of_eq (hc₁.mdifferentiableAt (by simp)) (hi 1) (map_one i)] at h
  simp only [i, mfderiv_multiplierOneVal D C] at h
  change (ContinuousLinearMap.id ℝ ↥𝔧).comp
      (groupTangentConjugation I₁ g : ↥𝔧 →L[ℝ] ↥𝔧) =
    (groupTangentConjugation I₁ g.val : ↥𝔧 →L[ℝ] ↥𝔧).comp
      (ContinuousLinearMap.id ℝ ↥𝔧) at h
  rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h
  exact h

private theorem adjointGeneralizedFixedDimension_multiplierOne (g : G₀) :
    adjointGeneralizedFixedDimension I₁ g = adjointGeneralizedFixedDimension I₁ g.val :=
  congrArg (fun T : ↥𝔧 →L[ℝ] ↥𝔧 => Module.finrank ℝ (Module.End.maxGenEigenspace T.toLinearMap 1))
    (groupTangentConjugation_multiplierOne D C g)

/-- A Harris regular semisimple multiplier-one point is regular for the multiplier-one Lie group. -/
theorem isHarishChandraRegular_normOneUnitary {g : G₀}
    (hg : KottwitzReal.IsRegularSemisimple D C g.val.val) : IsHarishChandraRegular I₁ g := by
  have h := isHarishChandraRegular_normalized D C hg
  rw [normalized_normOne] at h
  intro x
  simpa only [adjointGeneralizedFixedDimension_multiplierOne D C] using h x.val

include C in
private theorem multiplierOne_eq_connectedComponent :
    (normOneUnitary σ : Set G₁) = connectedComponent (1 : G₁) := by
  ext g
  change multiplier σ g.val = 1 ↔ g ∈ connectedComponent (1 : G₁)
  rw [connectedComponent_normOne D C]
  simp

include C in
private theorem preconnectedSpace_multiplierOne : PreconnectedSpace G₀ := by
  apply isPreconnected_iff_preconnectedSpace.mp
  rw [multiplierOne_eq_connectedComponent D C]
  exact isPreconnected_connectedComponent

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 800000 in
private theorem ad_multiplierOne (X : ComplexGroupLieAlgebra I₁ G₀) :
    LieAlgebra.ad ℂ (ComplexGroupLieAlgebra I₁ G₀) X =
      LieAlgebra.ad ℂ (ComplexGroupLieAlgebra I₁ G₁) X := by
  let A₀ : ComplexGroupLieAlgebra I₁ G₀ →ₗ[ℂ] Module.End ℂ (ComplexGroupLieAlgebra I₁ G₀) :=
    (LieAlgebra.ad ℂ (ComplexGroupLieAlgebra I₁ G₀)).toLinearMap
  let A₁ : ComplexGroupLieAlgebra I₁ G₀ →ₗ[ℂ] Module.End ℂ (ComplexGroupLieAlgebra I₁ G₀) :=
    (LieAlgebra.ad ℂ (ComplexGroupLieAlgebra I₁ G₁)).toLinearMap
  change A₀ X = A₁ X
  apply LinearMap.ext
  intro Y
  induction X using TensorProduct.inductionOn with
  | tmul s X =>
    induction Y using TensorProduct.inductionOn with
    | tmul t Y =>
      exact congrArg (fun Z : ↥𝔧 => (s * t) ⊗ₜ[ℝ] Z) ((multiplierOneTangentEquiv D C).map_lie X Y)
    | add Y Z hY hZ => simp only [map_add, hY, hZ]
  | add X Z hX hZ => simp only [map_add, LinearMap.add_apply, hX, hZ]

set_option maxHeartbeats 800000 in
private theorem hasInnerComplexAdjoint_multiplierOne : HasInnerComplexAdjoint (G := G₀) I₁ := by
  intro g
  obtain ⟨Xs, hXs⟩ := hasInnerComplexAdjoint_normOne D C g.val
  have hadj : complexGroupAdjoint I₁ g = complexGroupAdjoint I₁ g.val :=
    congrArg (fun T : ↥𝔧 →L[ℝ] ↥𝔧 => T.toLinearMap.baseChange ℂ)
      (groupTangentConjugation_multiplierOne D C g)
  let b := (Module.finBasis ℝ (GroupLieAlgebra I₁ G₀)).baseChange ℂ
  have hmatrix := congrArg
    (fun T : Module.End ℂ (ComplexGroupLieAlgebra I₁ G₀) => LinearMap.toMatrix b b T) hadj
  refine ⟨Xs, ?_⟩
  rw [hmatrix]
  simp only [ad_multiplierOne D C]
  exact hXs

set_option maxHeartbeats 800000 in
/-- The multiplier-one Harris group satisfies the conditions of the Harish-Chandra class. -/
theorem isHarishChandraClass_normOneUnitary : IsHarishChandraClass (G := G₀) I₁ := by
  obtain ⟨hrad, _, _, hcenter⟩ := isHarishChandraClass_normOne D C
  let : PreconnectedSpace G₀ := preconnectedSpace_multiplierOne D C
  let : IsNoetherian ℝ (GroupLieAlgebra I₁ G₁) := inferInstanceAs (IsNoetherian ℝ ↥𝔧)
  let : IsNoetherian ℝ (GroupLieAlgebra I₁ G₀) := inferInstanceAs (IsNoetherian ℝ ↥𝔧)
  let : LieAlgebra.HasCentralRadical ℝ (GroupLieAlgebra I₁ G₁) := ⟨hrad⟩
  let : LieAlgebra.HasCentralRadical ℝ (GroupLieAlgebra I₁ G₀) :=
    Langlands.Algebra.LieCentralRadical.hasCentralRadical_of_lieEquiv
      (multiplierOneTangentEquiv D C).symm
  let : IsTopologicalGroup G₀ := topologicalGroup_of_lieGroup I₁ ∞
  let : IsTopologicalGroup G₁ := topologicalGroup_of_lieGroup I₁ ∞
  refine ⟨LieAlgebra.HasCentralRadical.radical_eq_center,
    Finite.of_injective (fun _ : ConnectedComponents G₀ => ()) (fun _ _ _ => Subsingleton.elim _ _),
    hasInnerComplexAdjoint_multiplierOne D C, ?_⟩
  have h₀ : Subgroup.connectedComponentOfOne G₀ = ⊤ := by
    ext x
    change x ∈ connectedComponent (1 : G₀) ↔ x ∈ (Set.univ : Set G₀)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
  have h₁ : normOneUnitary σ = Subgroup.connectedComponentOfOne G₁ :=
    SetLike.coe_injective (multiplierOne_eq_connectedComponent D C)
  have hmap : (identityComponentDerivedSubgroup G₀).map (normOneUnitary σ).subtype =
      identityComponentDerivedSubgroup G₁ := by
    simp only [identityComponentDerivedSubgroup, Subgroup.map_subtype_commutator,
      Subgroup.map_commutator, h₀, Subgroup.map_top, Subgroup.range_subtype,
      h₁]
  let e := (identityComponentDerivedSubgroup G₀).equivMapOfInjective
    (normOneUnitary σ).subtype Subtype.val_injective
  let e' := e.trans (MulEquiv.subgroupCongr hmap)
  exact Finite.of_injective (Subgroup.centerCongr e') (Subgroup.centerCongr e').injective

end Langlands.RealReductive.Bridge
