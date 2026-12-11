import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof
import Langlands.Representation.RealReductive.FullSliceCharacterConjugation
import Langlands.Representation.RealReductive.FullSliceLocalTraceDensity
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof

noncomputable section

open Function Langlands.Analysis.OperatorIdeals MeasureTheory MeasureTheory.Measure Set
  TopologicalSpace
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition by a smooth homeomorphism acts linearly on full slice tests. -/
def fullSlicePullbackTest (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {χ : R.splitComponent →* ℂˣ} (b : G ≃ₜ G) (hb : ContMDiff I I ∞ b) :
    TestFunction R χ →ₗ[ℂ] TestFunction R χ where
  toFun f := ⟨f.val ∘ b, (R.mem_testFunction_of_fullSlice h₀ hs).mpr
    ⟨((R.mem_testFunction_of_fullSlice h₀ hs).mp f.property).1.comp hb,
      ((R.mem_testFunction_of_fullSlice h₀ hs).mp f.property).2.comp_homeomorph b⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
  {π : HilbertRepresentation.{v, w} G} {Θ : G → ℂ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem localRegularTraceDensity_changeVariables [MeasurableSpace G] [BorelSpace G]
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hΘ : IsLocalRegularTraceDensity (R := R) π χ μ Θ)
    (b : G ≃ₜ G) (hbs : ContMDiff I I ∞ b.symm)
    (hμb : MeasurePreserving b (μ.map (R.fullSliceEquiv h₀)) (μ.map (R.fullSliceEquiv h₀)))
    (L M : π.Space →L[ℂ] π.Space) (c : ℂ)
    (hact : ∀ y, π.action (b y) = c • ((L.comp (π.action y)).comp M))
    (hML : M.comp L = ContinuousLinearMap.id ℂ π.Space)
    {x : G} (hx : R.IsRegular x) (hbx : R.IsRegular (b x)) :
    Θ (b x) = c * Θ x := by
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let emb := e.toHomeomorph.measurableEmbedding
  let embB := b.measurableEmbedding
  obtain ⟨U, hxU, hUreg, hUtrace⟩ := hΘ.2 x hx
  obtain ⟨V, hbxV, hVreg, hVtrace⟩ := hΘ.2 (b x) hbx
  let W : Set G := (U : Set G) ∩ b ⁻¹' (V : Set G)
  have hW : IsOpen W := U.isOpen.inter (V.isOpen.preimage b.continuous)
  have hleft : ContinuousOn (Θ ∘ b) W :=
    hΘ.1.comp b.continuous.continuousOn (fun _ hy => hVreg hy.2)
  have hright : ContinuousOn (fun y => c * Θ y) W :=
    continuousOn_const.mul (hΘ.1.mono fun _ hy => hUreg hy.1)
  refine (R.eqOn_of_fullSlice_test_integrals (μ := μ) (χ := χ) h₀ hs hW hleft hright ?_)
    (show x ∈ W from ⟨hxU, hbxV⟩)
  intro f hf
  let fb := R.fullSlicePullbackTest h₀ hs b.symm hbs f
  have hfb : tsupport fb.val ⊆ V := by
    change tsupport (f.val ∘ b.symm) ⊆ V
    rw [tsupport_comp_eq_preimage f.val b.symm]
    intro y hy
    simpa only [mem_preimage, Homeomorph.apply_symm_apply] using (hf hy).2
  have hfb_b (y : G) : fb.val (b y) = f.val y :=
    congrArg f.val (b.symm_apply_apply y)
  obtain ⟨hi, T, hTc, ht, hI⟩ := hUtrace f (hf.trans inter_subset_left)
  obtain ⟨hib, Tb, _, htb, hIb⟩ := hVtrace fb hfb
  have hTit (v : π.Space) :
      Integrable (fun y : G => f.val y • π.action y v) m ∧
        T v = ∫ y : G, f.val y • π.action y v ∂m :=
    ⟨emb.integrable_map_iff.mpr (hI v).1, (hI v).2.trans
      (emb.integral_map (fun y : G => f.val y • π.action y v)).symm⟩
  have hTb (v : π.Space) : Tb v = ∫ y : G, fb.val y • π.action y v ∂m :=
    (hIb v).2.trans (emb.integral_map (fun y : G => fb.val y • π.action y v)).symm
  have hTb_eq : Tb = c • ((L.comp T).comp M) := by
    ext1 v
    let F (y : G) := f.val y • π.action y (M v)
    calc
      Tb v = ∫ y, fb.val y • π.action y v ∂m := hTb v
      _ = ∫ y, fb.val (b y) • π.action (b y) v ∂m :=
        (hμb.integral_comp embB (fun y : G => fb.val y • π.action y v)).symm
      _ = ∫ y, c • L (F y) ∂m := by
        apply integral_congr_ae (ae_of_all _ fun y => ?_)
        rw [hfb_b, hact]
        simp only [F, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul,
          smul_comm (f.val y) c]
      _ = c • L (∫ y, F y ∂m) := by
        rw [integral_smul, L.integral_comp_comm (hTit (M v)).1]
      _ = (c • ((L.comp T).comp M)) v := by rw [← (hTit (M v)).2]; rfl
  have hmul :
      (fun y : G => f.val y * Θ (b y)) = (fun y : G => fb.val y * Θ y) ∘ b :=
    funext fun y => congrArg (fun z => z * Θ (b y)) (hfb_b y).symm
  have hIe : Integrable (fun y : G => f.val y * Θ (b y)) m := by
    rw [hmul]
    exact (hμb.integrable_comp_emb embB).mpr (emb.integrable_map_iff.mpr hib)
  refine ⟨emb.integrable_map_iff.mp hIe, ?_, ?_⟩
  · simpa only [mul_left_comm c] using hi.const_mul c
  · calc
      (∫ y : R.zeroGroup, f.val y * (Θ ∘ b) y ∂μ) =
          ∫ y : G, f.val y * Θ (b y) ∂m :=
        (emb.integral_map (fun y : G => f.val y * Θ (b y))).symm
      _ = ∫ y : G, fb.val y * Θ y ∂m := by
        rw [hmul]
        exact hμb.integral_comp embB (fun y : G => fb.val y * Θ y)
      _ = operatorTrace Tb :=
        (emb.integral_map (fun y : G => fb.val y * Θ y)).trans htb.symm
      _ = c * operatorTrace T := by
        have hcom := operatorTraceCyclicity _ _ T L M hTc
        rw [hTb_eq, operatorTrace_smul _ _ hcom.1, hcom.2.2, hML,
          ContinuousLinearMap.comp_id]
      _ = ∫ y : R.zeroGroup, f.val y * (c * Θ y) ∂μ := by
        rw [ht, ← integral_const_mul]
        simp only [mul_left_comm c]

set_option backward.isDefEq.respectTransparency false in
/-- A continuous local trace density on a full slice is invariant under conjugation
on the regular set. -/
theorem localRegularTraceDensity_conj (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hΘ : IsLocalRegularTraceDensity (R := R) π χ μ Θ) (a : G) {x : G}
    (hx : R.IsRegular x) : Θ (a * x * a⁻¹) = Θ x := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let m := μ.map (R.fullSliceEquiv h₀)
  let : m.IsHaarMeasure := (R.fullSliceEquiv h₀).isHaarMeasure_map μ
  let : m.IsMulRightInvariant := R.isMulRightInvariant_of_isHaarMeasure m
  let b := (Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)
  have hbs : ContMDiff I I ∞ b.symm := by
    change ContMDiff I I ∞ (fun y : G => a⁻¹ * (y * (a⁻¹)⁻¹))
    exact contMDiff_const.mul (contMDiff_id.mul contMDiff_const)
  have hμb : MeasurePreserving b m m :=
    (measurePreserving_mul_right m a⁻¹).comp (measurePreserving_mul_left m a)
  have ha (y : G) : π.action (b y) =
      (1 : ℂ) • (((π.action a).comp (π.action y)).comp (π.action a⁻¹)) := by
    change π.action (a * y * a⁻¹) = _
    rw [map_mul, map_mul, one_smul]
    rfl
  have ha' : (π.action a⁻¹).comp (π.action a) = ContinuousLinearMap.id ℂ π.Space := by
    change π.action a⁻¹ * π.action a = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  have he := R.localRegularTraceDensity_changeVariables h₀ hs hΘ b hbs hμb
    (π.action a) (π.action a⁻¹) 1 ha ha' hx ((R.isRegular_mul_mul_inv_iff a x).mpr hx)
  change Θ (b x) = Θ x
  exact he.trans (one_mul _)

set_option backward.isDefEq.respectTransparency false in
/-- If a central element acts by a scalar, its translate of the local trace density
on a full slice is multiplied by that scalar on the regular set. -/
theorem localRegularTraceDensity_mul_of_mem_center
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hΘ : IsLocalRegularTraceDensity (R := R) π χ μ Θ) (z : G) (hz : z ∈ Subgroup.center G)
    (c : ℂ) (hπ : ∀ v : π.Space, π.action z v = c • v) {x : G} (hx : R.IsRegular x) :
    Θ (z * x) = c * Θ x := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let m := μ.map (R.fullSliceEquiv h₀)
  let : m.IsHaarMeasure := (R.fullSliceEquiv h₀).isHaarMeasure_map μ
  let b := Homeomorph.mulLeft z
  have hbs : ContMDiff I I ∞ b.symm := contMDiff_const.mul contMDiff_id
  have hμb : MeasurePreserving b m m := measurePreserving_mul_left m z
  let id := ContinuousLinearMap.id ℂ π.Space
  have hact (y : G) : π.action (b y) = c • ((id.comp (π.action y)).comp id) := by
    ext1 v
    change π.action (z * y) v = c • π.action y v
    rw [map_mul, mul_apply_eq_comp, hπ]
  have hadj : R.adjoint z = 1 := LinearEquiv.ext (R.adjoint_eq_self_of_mem_center hz)
  have he : R.adjoint (z * x) = R.adjoint x := by rw [map_mul, hadj, one_mul]
  have hreg : R.IsRegular (z * x) := by
    simpa only [IsRegular, weylDiscriminant, weylDiscriminantCoefficients, he] using hx
  exact R.localRegularTraceDensity_changeVariables h₀ hs hΘ b hbs hμb
    id id c hact (ContinuousLinearMap.comp_id _) hx hreg

end Langlands.RealReductive.RealReductiveGroup
