import Langlands.Shimura.PEL.HarrisKottwitzMatrixRealization
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Langlands.Shimura.PEL.HarrisNormOneTemperedGeometry
import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension

/-! # The matrix manifold of the full norm-one group -/

noncomputable section

open NumberField Algebra Langlands.LinearLieGroup Set Topology
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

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
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)

/-- The placewise matrix units of a norm-one point determine its multiplier. -/
def normOneMatrixUnit : G₁ →* Mˣ :=
  (Units.map (D.realMatrixEquiv C).toMonoidHom).comp
    ((AlgebraInvolution.baseChange σ ℝ).underlyingUnit.comp (normOne σ).subtype)

@[simp] theorem normOneMatrixUnit_val (g : G₁) :
    (normOneMatrixUnit D C g : M) = pointMatrices D C g.val :=
  rfl

/-- The matrix unit map realizes the full norm-one group as a closed subgroup.
Projection off the multiplier preserves closed sets since only two values of
the multiplier occur. -/
theorem isClosedEmbedding_normOneMatrixUnit :
    IsClosedEmbedding (normOneMatrixUnit D C) := by
  let j : G₁ → Mˣ × ℝˣ := fun g => (normOneMatrixUnit D C g, multiplier σ g.val)
  have hj : IsClosedEmbedding j :=
    Homeomorph.prodUnits.isClosedEmbedding.comp
      ((isClosedEmbedding_realPointMatrixUnit D C).comp
        (isClosed_normOne σ).isClosedEmbedding_subtypeVal)
  refine .of_continuous_injective_isClosedMap (continuous_fst.comp hj.continuous) ?_ ?_
  · intro x y h
    exact Subtype.ext (pointMatrices_injective D C (congrArg Units.val h))
  · intro S hS
    have hclosed : IsClosed (j '' S) := hj.isClosedMap S hS
    have himage : normOneMatrixUnit D C '' S =
        (fun m => (m, (1 : ℝˣ))) ⁻¹' (j '' S) ∪
        (fun m => (m, (-1 : ℝˣ))) ⁻¹' (j '' S) := by
      ext m
      constructor
      · rintro ⟨g, hg, rfl⟩
        rcases multiplier_eq_one_or_neg_one_normOne D g with h | h
        · exact Or.inl ⟨g, hg, Prod.ext rfl h⟩
        · exact Or.inr ⟨g, hg, Prod.ext rfl h⟩
      · rintro (⟨g, hg, h⟩ | ⟨g, hg, h⟩) <;> exact ⟨g, hg, congrArg Prod.fst h⟩
    rw [himage]
    exact (hclosed.preimage (continuous_id.prodMk continuous_const)).union
      (hclosed.preimage (continuous_id.prodMk continuous_const))

local notation "J" => (normOneMatrixUnit D C).range

/-- The norm-one group and its closed matrix image are topologically
isomorphic as groups. -/
def normOneMatrixEquiv : G₁ ≃ₜ* J := by
  let f := normOneMatrixUnit D C
  have hf := (isClosedEmbedding_normOneMatrixUnit D C).isEmbedding
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf.injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  refine ⟨e, hf.continuous.subtype_mk _, ?_⟩
  rw [hf.continuous_iff]
  exact continuous_subtype_val.congr fun y =>
    (congrArg Subtype.val (e.apply_symm_apply y)).symm

@[simp] theorem normOneMatrixEquiv_val (g : G₁) :
    ((normOneMatrixEquiv D C g : Mˣ) : M) = pointMatrices D C g.val :=
  rfl

/-- The Lie subspace of the closed matrix image of the norm-one group. -/
def normOneMatrixLie : Submodule ℝ M :=
  lieSubmodule J (isClosedEmbedding_normOneMatrixUnit D C).isClosed_range

/-- The Lie subspace supplies the exponential charts on the matrix image. -/
theorem normOneMatrixExp : IsExpLieAlgebra J (normOneMatrixLie D C) :=
  isExpLieAlgebra_of_isClosed J (isClosedEmbedding_normOneMatrixUnit D C).isClosed_range

/-- The charted space on the closed matrix image, using its Lie subspace. -/
@[implicit_reducible]
def normOneMatrixChartedSpace :
    @ChartedSpace ↥(normOneMatrixLie D C)
      (inferInstance : PseudoMetricSpace ↥(normOneMatrixLie D C)).toUniformSpace.toTopologicalSpace
      ↥(normOneMatrixUnit D C).range inferInstance :=
  (normOneMatrixExp D C).chartedSpace

local notation "e" => normOneMatrixEquiv D C
local notation "𝔧" => normOneMatrixLie D C
local notation "h𝔧" => normOneMatrixExp D C

/-- Smoothness by local ambient extensions agrees with smoothness in the
exponential charts of the full matrix image. -/
theorem isSmoothOnNormOne_iff_contMDiff_matrix (f : G₁ → ℂ) :
    letI := normOneMatrixChartedSpace D C
    IsSmoothOnNormOne σ f ↔
      ContMDiff 𝓘(ℝ, 𝔧) 𝓘(ℝ, ℂ) ∞ (f ∘ (e).symm) := by
  let : Module.Finite ℚ A := D.finite_rat
  refine Iff.trans ?_ (((h𝔧).contMDiff_iff_expG (f ∘ (e).symm)).symm)
  constructor
  · intro hf g
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    let b := AlgebraInvolution.realLinearCoordinates A
    let a : M →L[ℝ] (Fin _ → ℝ) :=
      (b.toLinearMap.comp (D.realMatrixEquiv C).symm.toLinearMap).toContinuousLinearMap
    let k (y : 𝔧) := (e).symm (g * (h𝔧).expG y)
    let p (y : 𝔧) := a (((g * (h𝔧).expG y : J) : Mˣ) : M)
    have ha (z : G₁) : a ((e z : Mˣ) : M) = b z.val.realElement := by
      change b ((D.realMatrixEquiv C).symm (D.realMatrixEquiv C z.val.realElement)) = _
      rw [AlgEquiv.symm_apply_apply]
    have hc : ContDiff ℝ ∞ p := by
      have h := ((h𝔧).contMDiff_iff_expG (fun y : J => ((y : Mˣ) : M))).mp
        ((h𝔧).contMDiff_val ∞) g
      exact a.contDiff.comp h
    have hvalue (y : 𝔧) : p y = b (k y).val.realElement := by
      rw [← ha (k y)]
      simp only [p, k, (e).apply_symm_apply]
    obtain ⟨U, F, hU, hx, hF, hfF⟩ := hf _ b (k x)
    rw [← hvalue] at hx
    have hlocal := (hF.contDiffAt (hU.mem_nhds hx)).comp x hc.contDiffAt
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [hc.continuous.continuousAt.eventually_mem (hU.mem_nhds hx)] with y hy
    exact (hfF (k y) (by rwa [← hvalue])).trans (congrArg F (hvalue y).symm)
  · intro hf d b g
    let a : (Fin d → ℝ) →L[ℝ] M :=
      ((D.realMatrixEquiv C).toLinearMap.comp b.symm.toLinearMap).toContinuousLinearMap
    let c : M := ((((e g)⁻¹ : J) : Mˣ) : M)
    let v (y : Fin d → ℝ) : M := c * a y
    let U := v ⁻¹' (h𝔧).nhdOne
    let l (y : Fin d → ℝ) : 𝔧 :=
      subspaceProj 𝔧 ((expPartialHomeomorph M).symm (v y))
    have hv : ContDiff ℝ ∞ v := contDiff_const.mul a.contDiff
    have heq (k : G₁) : a (b k.val.realElement) = ((e k : Mˣ) : M) := by
      change D.realMatrixEquiv C (b.symm (b k.val.realElement)) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    have hOne : v (b g.val.realElement) = 1 := by
      change c * a (b g.val.realElement) = 1
      rw [heq]
      exact Units.inv_mul (e g : Mˣ)
    have hl : ContDiffOn ℝ ∞ l U :=
      (subspaceProj 𝔧).contDiff.comp_contDiffOn
        ((contDiffOn_expPartialHomeomorph_symm M).comp hv.contDiffOn
          (fun _ hy => (h𝔧).nhdOne_subset_target hy))
    have hF := hf (e g)
    refine ⟨U, fun y => f ((e).symm (e g * (h𝔧).expG (l y))),
      (h𝔧).isOpen_nhdOne.preimage hv.continuous, ?_, hF.comp_contDiffOn hl, ?_⟩
    · change v (b g.val.realElement) ∈ (h𝔧).nhdOne
      rw [hOne]
      exact (h𝔧).one_mem_nhdOne
    · intro k hk
      have hchart : ((h𝔧).chart (e g)) (e k) = l (b k.val.realElement) := by
        change subspaceProj 𝔧 ((expPartialHomeomorph M).symm
          (c * ((e k : Mˣ) : M))) = subspaceProj 𝔧 ((expPartialHomeomorph M).symm
            (c * a (b k.val.realElement)))
        rw [heq]
      have hsource : e k ∈ ((h𝔧).chart (e g)).source := by
        change c * ((e k : Mˣ) : M) ∈ (h𝔧).nhdOne
        rw [← heq]
        exact hk
      change f k = f ((e).symm (e g * (h𝔧).expG (l (b k.val.realElement))))
      rw [← hchart]
      change f k = f ((e).symm (((h𝔧).chart (e g)).symm (((h𝔧).chart (e g)) (e k))))
      rw [((h𝔧).chart (e g)).left_inv hsource, (e).symm_apply_apply]

local notation "τ𝔧" =>
  (inferInstance : PseudoMetricSpace ↥𝔧).toUniformSpace.toTopologicalSpace
local notation "I₁" => 𝓘(ℝ, 𝔧)

private theorem mem_normOneMatrixChart_source (x : J) : x ∈ ((h𝔧).chart x).source := by
  change (((x⁻¹ * x : J) : Mˣ) : M) ∈ (h𝔧).nhdOne
  simpa only [inv_mul_cancel, Subgroup.coe_one, Units.val_one] using (h𝔧).one_mem_nhdOne

/-- The exponential chart on the norm-one group obtained from its matrix image. -/
def normOneChart (x : G₁) : @OpenPartialHomeomorph G₁ ↥𝔧 inferInstance τ𝔧 :=
  (e).toHomeomorph.transOpenPartialHomeomorph ((h𝔧).chart (e x))

/-- The exponential charted space on the original norm-one group. -/
@[implicit_reducible]
def normOneChartedSpace : @ChartedSpace ↥𝔧 τ𝔧 G₁ inferInstance where
  atlas := range (normOneChart D C)
  chartAt := normOneChart D C
  mem_chart_source x := by
    change e x ∈ ((h𝔧).chart (e x)).source
    exact mem_normOneMatrixChart_source D C (e x)
  chart_mem_atlas := mem_range_self

/-- The inherited chart transitions make the norm-one group a smooth manifold. -/
theorem normOneIsManifold :
    letI := normOneChartedSpace D C
    IsManifold I₁ ∞ G₁ := by
  let := normOneChartedSpace D C
  let := normOneMatrixChartedSpace D C
  have hJ : IsManifold I₁ ∞ J := (h𝔧).isManifold ∞
  refine { compatible := ?_ }
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  let a (z : J) : @OpenPartialHomeomorph J ↥𝔧 inferInstance τ𝔧 := (h𝔧).chart z
  change ((e).toHomeomorph.transOpenPartialHomeomorph (a (e x))).symm.trans
    ((e).toHomeomorph.transOpenPartialHomeomorph (a (e y))) ∈ contDiffGroupoid ∞ I₁
  rw [Homeomorph.transOpenPartialHomeomorph_symm_trans]
  exact hJ.compatible (mem_range_self (e x)) (mem_range_self (e y))

/-- The matrix isomorphism and its inverse are smooth in the exponential charts. -/
theorem contMDiff_normOneMatrixEquiv :
    letI := normOneChartedSpace D C
    letI := normOneMatrixChartedSpace D C
    ContMDiff I₁ I₁ ∞ (e : G₁ → J) ∧ ContMDiff I₁ I₁ ∞ ((e).symm : J → G₁) := by
  let := normOneChartedSpace D C
  let := normOneMatrixChartedSpace D C
  have hlocal (g : J) :
      ContDiffAt ℝ ∞ (fun y : 𝔧 => (h𝔧).chart g (((h𝔧).chart g).symm y))
        ((h𝔧).chart g g) := by
    refine contDiff_id.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [((h𝔧).chart g).open_target.mem_nhds
      (((h𝔧).chart g).map_source (mem_normOneMatrixChart_source D C g))] with y hy
    exact ((h𝔧).chart g).right_inv hy
  constructor
  · intro x
    refine contMDiffAt_iff.mpr ⟨(e).continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞ (fun y : 𝔧 => (h𝔧).chart (e x)
      (e ((e).symm (((h𝔧).chart (e x)).symm y)))) _ ((h𝔧).chart (e x) (e x))
    simpa only [(e).apply_symm_apply] using (hlocal (e x)).contDiffWithinAt
  · intro g
    refine contMDiffAt_iff.mpr ⟨(e).symm.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞ (fun y : 𝔧 => (h𝔧).chart (e ((e).symm g))
      (e ((e).symm (((h𝔧).chart g).symm y)))) _ ((h𝔧).chart g g)
    simpa only [(e).apply_symm_apply] using (hlocal g).contDiffWithinAt

/-- The full norm-one group is a real Lie group in these charts. -/
theorem normOneLieGroup :
    letI := normOneChartedSpace D C
    LieGroup I₁ ∞ G₁ := by
  let := normOneChartedSpace D C
  let := normOneMatrixChartedSpace D C
  let : LieGroup I₁ ∞ J := (h𝔧).lieGroup ∞
  obtain ⟨he, he'⟩ := contMDiff_normOneMatrixEquiv D C
  refine { toIsManifold := normOneIsManifold D C, contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have hmul : ContMDiff ((I₁).prod I₁) I₁ ∞ (fun p : J × J => p.1 * p.2) :=
      contMDiff_mul I₁ ∞
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, map_mul, (e).symm_apply_apply]
      using he'.comp (hmul.comp (he.prodMap he))
  · simpa only [Function.comp_def, id_eq, map_inv, (e).symm_apply_apply]
      using he'.comp ((contMDiff_id.inv : ContMDiff I₁ I₁ ∞ (fun g : J => g⁻¹)).comp he)

/-- The local ambient smoothness predicate uses the smooth structure on the full group. -/
theorem isSmoothOnNormOne_iff_contMDiff (f : G₁ → ℂ) :
    letI := normOneChartedSpace D C
    IsSmoothOnNormOne σ f ↔ ContMDiff I₁ 𝓘(ℝ, ℂ) ∞ f := by
  let := normOneChartedSpace D C
  let := normOneMatrixChartedSpace D C
  let := normOneIsManifold D C
  let : IsManifold I₁ ∞ J := (h𝔧).isManifold ∞
  obtain ⟨he, he'⟩ := contMDiff_normOneMatrixEquiv D C
  refine (isSmoothOnNormOne_iff_contMDiff_matrix D C f).trans ⟨?_, ?_⟩
  · intro hf
    simpa only [Function.comp_def, (e).symm_apply_apply] using hf.comp he
  · exact fun hf => hf.comp he'

end Langlands.Shimura.KottwitzReal
