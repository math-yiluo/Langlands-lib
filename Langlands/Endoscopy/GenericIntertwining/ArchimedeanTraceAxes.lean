import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSystem

/-! # Prescribed spectral coordinates for restricted root rays -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open ArchimedeanFactors

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R}

namespace RootSpectrum

variable (S) (α : Module.Dual ℝ S.splitPart)

/-- Scale the trace dual so that the linear form has the prescribed value. -/
def traceVector (c : ℝ) : S.splitPart :=
  let H := (S.exists_isTraceDual_of_linearForm α).choose
  (c / α H) • H

private theorem dual_pos (ha : α ≠ 0) {H : S.splitPart} (h : S.IsTraceDual α H) :
    0 < α H := by
  have hn : (H : 𝔸) ≠ 0 := by
    intro hz
    apply ha
    ext X
    rw [← h, hz, traceForm_zero_left, LinearMap.zero_apply]
  rw [← h]
  exact S.traceForm_self_pos_of_mem H.property hn

theorem traceVector_eval (c : ℝ) (ha : α ≠ 0) : α (traceVector S α c) = c := by
  have hp := dual_pos S α ha (S.exists_isTraceDual_of_linearForm α).choose_spec
  exact (map_smul α _ _).trans (div_mul_cancel₀ _ hp.ne')

theorem traceVector_dual (c : ℝˣ) (ha : α ≠ 0) :
    ∃ d : ℝ, d ≠ 0 ∧ S.IsTraceDual (d • α) (traceVector S α c) := by
  have h := (S.exists_isTraceDual_of_linearForm α).choose_spec
  refine ⟨c.val / α (S.exists_isTraceDual_of_linearForm α).choose,
    div_ne_zero c.ne_zero (dual_pos S α ha h).ne', ?_⟩
  intro X
  simp only [traceVector, Submodule.coe_smul_of_tower, traceForm_smul_left, h X,
    LinearMap.smul_apply, smul_eq_mul]

/-- Graded data on the positive rays, with a prescribed nonzero evaluation
of each normalized ray on its axis. Extend to the other orientation by duality. -/
def graded (u : Module.Dual ℝ S.splitPart → ℝˣ)
    (D : Module.Dual ℝ S.splitPart → WallSpectrum) : RootSpectrum S :=
  ofPositive (fun β => traceVector S β (u β)) D fun β _ hp => by
    have hb : β ≠ 0 := fun he => by simp [he] at hp
    intro he
    have h := traceVector_eval S β (u β) hb
    rw [he, map_zero] at h
    exact (u β).ne_zero h.symm

variable (u : Module.Dual ℝ S.splitPart → ℝˣ) (D : Module.Dual ℝ S.splitPart → WallSpectrum)

private theorem ray_ne (ha : α ∈ S.rootDirections.roots) : α ≠ 0 := by
  obtain ⟨β,hβ,rfl⟩ := ha
  intro he
  have h := S.rootRay_abs hβ
  simp [he] at h

theorem graded_traceAxes : (graded S u D).TraceAxes := by
  intro β hb
  by_cases hp : 0 < β S.regularElement
  · simpa only [graded, ofPositive, ite_eq_left hp] using traceVector_dual S β (u β) (ray_ne S β hb)
  obtain ⟨d,hd,h⟩ := traceVector_dual S (-β) (u (-β)) (neg_ne_zero.mpr (ray_ne S β hb))
  refine ⟨d,hd,?_⟩
  intro X
  simp only [graded, ofPositive, ite_eq_right hp, Submodule.coe_neg]
  rw [← neg_one_smul ℝ (_ : 𝔸), traceForm_smul_left, h, neg_one_mul,
    smul_neg, LinearMap.neg_apply, neg_neg]

theorem graded_eval (ha : α ∈ S.rootDirections.roots) :
    α ((graded S u D).axis α) = (if 0 < α S.regularElement then u α else u (-α) : ℝˣ).val := by
  have hn := ray_ne S α ha
  by_cases hp : 0 < α S.regularElement
  · simpa only [graded, ofPositive, ite_eq_left hp] using traceVector_eval S α (u α) hn
  simpa only [graded, ofPositive, ite_eq_right hp, map_neg, LinearMap.neg_apply] using
    traceVector_eval S (-α) (u (-α)) (neg_ne_zero.mpr hn)

private theorem unique_axis {H K : S.splitPart} {d e : ℝ}
    (h : S.IsTraceDual (d • α) H) (k : S.IsTraceDual (e • α) K)
    (he : α H = α K) (hn : α K ≠ 0) : H = K := by
  have heq : d * α K = e * α H := (h K).symm.trans ((traceForm_comm _ _).trans (k H))
  rw [he] at heq
  have : d = e := mul_right_cancel₀ hn heq
  subst e
  exact h.unique k

/-- In a transported chamber, a trace computation and a single evaluation
identify the desired axis. The unknown coefficient in the trace computation
need not be specified in the spectral data. -/
theorem graded_axisAt (i : WeylLift.CompactLabel S) (ha : α ∈ S.rootDirections.roots)
    {H : i.pair.splitPart} {d : ℝ} (hd : i.pair.IsTraceDual (d • i.lift.split.dualMap α) H)
    (he : α (i.lift.split H) = (if 0 < α S.regularElement then u α else u (-α) : ℝˣ).val) :
    (graded S u D).axisAt i α = H := by
  obtain ⟨e,_,h⟩ := graded_traceAxes S u D α ha
  have ht := i.lift.inverseLift.traceDual_split h
  change i.pair.IsTraceDual (i.lift.split.dualMap (e • α)) ((graded S u D).axisAt i α) at ht
  rw [map_smul] at ht
  apply unique_axis i.pair _ ht hd
  · change α (i.lift.split (i.lift.split.symm _)) = α (i.lift.split H)
    rw [i.lift.split.apply_symm_apply, graded_eval S α u D ha, he]
  · change α (i.lift.split H) ≠ 0
    rw [he]
    exact Units.ne_zero _

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
