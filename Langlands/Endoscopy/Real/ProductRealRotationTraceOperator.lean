import Langlands.Endoscopy.Real.RealOuterPacketStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units

/-! # A continuous commuting operator on the real orthogonal group -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology Matrix.Norms.Operator

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EvenOrthogonal Filter

variable {m : ℕ} {d : ℝˣ}
local notation "V" => Space m ℝ
local notation "GL" => Matrix.GeneralLinearGroup (EvenOrthogonal.Index m) ℝ

private def lin : GL ≃* (V ≃ₗ[ℝ] V) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ V)

private theorem lin_apply {a : GL} {x : full m d} {c : ℝ}
    (ha : a.val = matrix x + c • 1) (v : V) : lin (m := m) a v = x.val v + c • v := by
  change a.val.mulVec v = _
  rw [ha,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,matrix,
    LinearMap.toMatrix'_mulVec]
  rfl

private theorem form_translate (x : full m d) (c : ℝ) (v w : V) :
    form m d (x.val v + c • v) (x.val w + c • w) =
    form m d ((x⁻¹).val v + c • v) ((x⁻¹).val w + c • w) := by
  have h₁ : form m d (x.val v) w = form m d v ((x⁻¹).val w) := by
    have h := x.property v (x.val.symm w)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h
  have h₂ : form m d v (x.val w) = form m d ((x⁻¹).val v) w := by
    have h := x.property (x.val.symm v) w
    rw [LinearEquiv.apply_symm_apply] at h
    exact h
  simp only [(form m d).map_add_left,(form m d).map_add_right,(form m d).map_smul_left,
    (form m d).map_smul_right,RingInvo.conj_id_apply,x.property v w,(x⁻¹).property v w,h₁,h₂]
  ring

/-- The two shifted matrices used in the rational operator are invertible. -/
def AdmitsShift (x : full m d) (c : ℝ) : Prop :=
  IsUnit (matrix x + c • 1) ∧ IsUnit (matrix x⁻¹ + c • 1)

private theorem quotient_apply {x : full m d} {c : ℝ} (h : AdmitsShift x c) (v : V) :
    lin (m := m) (h.1.unit * h.2.unit⁻¹) ((x⁻¹).val v + c • v) = x.val v + c • v := by
  rw [← lin_apply (x := x⁻¹) h.2.unit_spec,← lin_apply (x := x) h.1.unit_spec,
    map_mul,map_inv]
  exact congrArg (lin (m := m) h.1.unit) ((lin (m := m) h.2.unit).symm_apply_apply v)

private theorem surjective_shift {x : full m d} {c : ℝ} (h : AdmitsShift x c) :
    Function.Surjective (fun v : V => (x⁻¹).val v + c • v) := by
  simpa only [← lin_apply (x := x⁻¹) h.2.unit_spec] using (lin (m := m) h.2.unit).surjective

private def quotient {x : full m d} {c : ℝ} (h : AdmitsShift x c) : full m d :=
  ⟨lin (m := m) (h.1.unit * h.2.unit⁻¹),by
    intro v w
    obtain ⟨v,rfl⟩ := surjective_shift h v
    obtain ⟨w,rfl⟩ := surjective_shift h w
    rw [quotient_apply h,quotient_apply h,form_translate]⟩

/-- The rational function `(x + cI)(x⁻¹ + cI)⁻¹` with value one outside its domain. -/
def orthogonalPerturbation (x : full m d) (c : ℝ) : full m d :=
  if h : AdmitsShift x c then quotient h else 1

variable {x : full m d} {c : ℝ}

theorem orthogonalPerturbation_apply (h : AdmitsShift x c) (v : V) :
    (orthogonalPerturbation x c).val ((x⁻¹).val v + c • v) = x.val v + c • v := by
  rw [orthogonalPerturbation,dite_eq_left h]
  exact quotient_apply h v

theorem orthogonalPerturbation_eq (h : AdmitsShift x c) {y : full m d}
    (hy : ∀ v : V, y.val ((x⁻¹).val v + c • v) = x.val v + c • v) :
    orthogonalPerturbation x c = y := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  obtain ⟨v,rfl⟩ := surjective_shift h v
  exact (orthogonalPerturbation_apply h v).trans (hy v).symm

theorem commute_orthogonalPerturbation (h : AdmitsShift x c) :
    Commute x (orthogonalPerturbation x c) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  obtain ⟨v,rfl⟩ := surjective_shift h v
  change x.val ((orthogonalPerturbation x c).val (x.val.symm v + c • v)) =
    (orthogonalPerturbation x c).val (x.val (x.val.symm v + c • v))
  have e : x.val (x.val.symm v + c • v) = x.val.symm (x.val v) + c • x.val v := by simp
  rw [e,show x.val.symm = (x⁻¹).val from rfl,orthogonalPerturbation_apply h,
    orthogonalPerturbation_apply h,map_add,map_smul]

private theorem continuous_orthoMatrix (m : ℕ) (d : ℝˣ) :
    Continuous (matrix (m := m) (d := d)) :=
  Units.continuous_val.comp (show Continuous (realFullGL m d) from continuous_induced_dom)

theorem eventually_admitsShift (x : full m d) : ∀ᶠ c : ℝ in 𝓝 0, AdmitsShift x c := by
  have aux (y : full m d) : ∀ᶠ c : ℝ in 𝓝 0, IsUnit (matrix y + c • 1) := by
    have hc : Continuous (fun c : ℝ => matrix y + c • 1) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by
      rw [zero_smul,add_zero]; exact Units.nhds (realFullGL m d y))
  exact (aux x).and (aux x⁻¹)

private theorem tendsto_shift (hx : IsUnit (matrix x + c • 1)) :
    ∃ f : full m d → GL, Tendsto f (𝓝 x) (𝓝 hx.unit) ∧
      ∀ᶠ y in 𝓝 x, (f y).val = matrix y + c • 1 := by
  let f (y : full m d) : GL := if h : IsUnit (matrix y + c • 1) then h.unit else 1
  have hc : Continuous (fun y : full m d => matrix y + c • 1) :=
    (continuous_orthoMatrix m d).add continuous_const
  have he : ∀ᶠ y in 𝓝 x, (f y).val = matrix y + c • 1 := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hx)] with y hy
    unfold f
    rw [dite_eq_left (show IsUnit (matrix y + c • 1) from hy)]
    rfl
  refine ⟨f,Units.isOpenEmbedding_val.isEmbedding.isInducing.tendsto_nhds_iff.mpr ?_,he⟩
  exact (hc.tendsto x).congr' (EventuallyEq.symm he)

theorem AdmitsShift.eventually (h : AdmitsShift x c) : ∀ᶠ y in 𝓝 x, AdmitsShift y c := by
  have h₁ := (tendsto_shift h.1).choose_spec.2
  have h₂ := (tendsto_shift h.2).choose_spec.2
  filter_upwards [h₁,(continuous_inv.tendsto x).eventually h₂] with y hy hy'
  exact ⟨⟨_,hy⟩,⟨_,hy'⟩⟩

theorem continuousAt_orthogonalPerturbation (h : AdmitsShift x c) :
    ContinuousAt (fun y => orthogonalPerturbation y c) x := by
  have e (y : full m d) (hy : AdmitsShift y c) :
      realFullGL m d (orthogonalPerturbation y c) = hy.1.unit * hy.2.unit⁻¹ := by
    rw [orthogonalPerturbation,dite_eq_left hy]
    exact (lin (m := m)).symm_apply_apply _
  obtain ⟨f,hf,he⟩ := tendsto_shift h.1
  obtain ⟨g,hg,he'⟩ := tendsto_shift h.2
  apply (show Topology.IsInducing (realFullGL m d) from ⟨rfl⟩).tendsto_nhds_iff.mpr
  rw [e x h]
  refine (hf.mul (hg.comp (continuous_inv.tendsto x)).inv).congr' ?_
  filter_upwards [h.eventually,he,(continuous_inv.tendsto x).eventually he'] with y hy h₁ h₂
  change f y * (g y⁻¹)⁻¹ = realFullGL m d (orthogonalPerturbation y c)
  rw [e y hy,show f y = hy.1.unit from Units.ext h₁,show g y⁻¹ = hy.2.unit from Units.ext h₂]

/-- Near a shift with special orthogonal value the determinant remains one. -/
theorem eventually_special_orthogonalPerturbation (h : AdmitsShift x c)
    (hx : orthogonalPerturbation x c ∈ special m d) :
    ∀ᶠ y in 𝓝 x, orthogonalPerturbation y c ∈ special m d := by
  have hc := ((continuous_orthoMatrix m d).matrix_det.continuousAt.comp
    (continuousAt_orthogonalPerturbation h))
  have hn : (matrix (orthogonalPerturbation x c)).det ≠ -1 := by
    rw [(mem_special_iff _).mp hx]; norm_num
  filter_upwards [hc.preimage_mem_nhds (isOpen_ne.mem_nhds hn)] with y hy
  exact by_contradiction fun h' => hy ((notMem_special_iff _).mp h')

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
