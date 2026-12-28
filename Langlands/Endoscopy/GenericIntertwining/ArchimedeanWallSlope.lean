import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallConeIntegral
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinementCone

/-! # Growth of wall coordinates under parabolic refinement -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Filter Set

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q} {p : ℂ → P.ComplexDual}
  {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)}

/-- All trace-dual evaluations for inversions are affine with positive real slope. -/
def PositiveSlope (w : WeylLift P Q) (p : ℂ → P.ComplexDual) : Prop :=
  ∀ α ∈ w.inversions, ∀ X, P.IsTraceDual α X →
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℂ, ∀ z, p z X = a * z + b

theorem PositiveSlope.wall {α : Module.Dual ℝ P.splitPart} {H : P.splitPart}
    (hα : α ∈ P.positiveRoots) (hd : P.IsTraceDual α H)
    (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) (hp : ∀ z, p z H = z) : w.PositiveSlope p := by
  intro β hβ X hX
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hi β hβ)
  have hc : 0 < c := pos_of_mul_pos_left (show 0 < c * α P.regularElement from hβ.1.2) hα.2.le
  have he : P.splitTraceForm H = α := LinearMap.ext hd
  have h : P.IsTraceDual (c • α) (c • H) := by
    intro Y
    rw [← P.splitTraceForm_apply, map_smul, he]
  refine ⟨c, hc, 0, fun z => ?_⟩
  rw [hX.unique h, map_smul, hp, Complex.real_smul, add_zero]

theorem PositiveSlope.reverse (hp : w.PositiveSlope p) :
    w.inverseLift.PositiveSlope (fun z => w.parameter (p (-z))) := by
  intro β hβ X hX
  have hβ' : -w.split.symm.dualMap β ∈ w.inversions := by
    refine ⟨⟨P.isRoot_neg (w.isRoot_split hβ.1.1), neg_pos.mpr hβ.2⟩, ?_⟩
    change -(β (w.split.symm (w.split Q.regularElement))) < 0
    rw [LinearEquiv.symm_apply_apply]
    exact neg_lt_zero.mpr hβ.1.2
  have hX' : P.IsTraceDual (-w.split.symm.dualMap β) (-(w.split X)) := by
    intro Y
    change traceForm (-(w.split X : 𝔸)) (Y : 𝔸) = -(w.split.symm.dualMap β Y)
    rw [← neg_one_smul ℝ (w.split X : 𝔸), traceForm_smul_left, w.traceDual_split hX Y, neg_one_mul]
  obtain ⟨a, ha, b, h⟩ := hp _ hβ' _ hX'
  refine ⟨a, ha, -b, fun z => ?_⟩
  change p (-z) (w.split X) = _
  have he := h (-z)
  rw [map_neg, mul_neg] at he
  exact by rw [← neg_neg (p (-z) _), he]; ring

theorem PositiveSlope.eventually (hp : w.PositiveSlope p) (c : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ z : ℂ, t ≤ z.re → p z ∈ w.inversionCone c := by
  have h : ∀ᶠ t : ℝ in atTop, ∀ α ∈ w.inversions, ∀ X, P.IsTraceDual α X →
      ∀ z : ℂ, t ≤ z.re → c < (p z X).re := by
    apply (eventually_all_finite w.inversions_finite).mpr
    intro α hα
    obtain ⟨H, hH⟩ := P.exists_isTraceDual_of_linearForm α
    obtain ⟨a, ha, b, he⟩ := hp α hα H hH
    filter_upwards [eventually_gt_atTop ((c - b.re) / a)] with t ht X hX z hz
    rw [hX.unique hH, he, Complex.add_re, Complex.re_ofReal_mul]
    exact sub_lt_iff_lt_add.mp ((div_lt_iff₀' ha).mp (ht.trans_le hz))
  exact h.mono fun _ ht z hz α hα X hX => ht α hα X hX z hz

theorem split_refinement_outer (hr : W.rep = w.rep) (Y : Q.splitPart) :
    W.split (Q.refinementSplitEquiv B (0, Y)) = P.refinementSplitEquiv A (0, w.split Y) := by
  apply Subtype.ext
  rw [W.split_eq_ad, hr, Q.coe_refinementSplitEquiv, P.coe_refinementSplitEquiv, w.split_eq_ad]
  simp

theorem refinement_inversion (hr : W.rep = w.rep)
    (hi : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    {α : Module.Dual ℝ (P.refinement A).splitPart} (hα : α ∈ W.inversions) :
    P.refinementOuterRoot A α ∈ w.inversions := by
  have hi' : W.split (Q.refinementSplitEquiv B (B.regularElement, 0)) =
      P.refinementSplitEquiv A (A.regularElement, 0) := by
    apply Subtype.ext
    rw [W.split_eq_ad, hr, Q.coe_refinementSplitEquiv, P.coe_refinementSplitEquiv]
    simpa using hi
  let β := -W.split.dualMap α
  have hβ : β ∈ (Q.refinement B).positiveRoots :=
    ⟨(Q.refinement B).isRoot_neg (W.inverseLift.isRoot_split hα.1.1), neg_pos.mpr hα.2⟩
  have he (Y : Q.splitPart) : Q.refinementOuterRoot B β Y =
      -P.refinementOuterRoot A α (w.split Y) := by
    change -α (W.split (Q.refinementSplitEquiv B (0, Y))) = _
    rw [split_refinement_outer hr]
    rfl
  have hne : P.refinementOuterRoot A α ≠ 0 := by
    intro hz
    have h₁ := (P.positiveRoot_refinement_cases A hα.1).resolve_left (fun h => h.1.1 hz)
    have hz' : Q.refinementOuterRoot B β = 0 := LinearMap.ext fun Y => by
      rw [he, hz, LinearMap.zero_apply, LinearMap.zero_apply, neg_zero]
    have h₂ := (Q.positiveRoot_refinement_cases B hβ).resolve_left (fun h => h.1.1 hz')
    have h : 0 < -α (W.split (Q.refinementSplitEquiv B (B.regularElement, 0))) := h₂.2.2
    rw [hi'] at h
    exact (neg_pos.mp h).not_ge h₁.2.2.le
  have h₁ := (P.positiveRoot_refinement_cases A hα.1).resolve_right (fun h => hne h.1)
  have h₂ : Q.refinementOuterRoot B β ≠ 0 := by
    intro hz
    have h := he (w.split.symm P.regularElement)
    rw [hz, LinearMap.zero_apply, LinearEquiv.apply_symm_apply] at h
    exact h₁.2.ne (neg_eq_zero.mp h.symm).symm
  have h₃ := (Q.positiveRoot_refinement_cases B hβ).resolve_right (fun h => h₂ h.1)
  exact ⟨h₁, neg_pos.mp ((he Q.regularElement) ▸ h₃.2)⟩

theorem PositiveSlope.refinement (hp : w.PositiveSlope p) (hr : W.rep = w.rep)
    (hi : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸)) (x : A.ComplexDual) :
    W.PositiveSlope (fun z => P.parabolicRefinementParameter A x (p z)) := by
  intro α hα H hH
  obtain ⟨⟨X,Y⟩, rfl⟩ := (P.refinementSplitEquiv A).surjective H
  have hY := (P.refinement_traceDual A hH).2
  obtain ⟨a, ha, b, h⟩ := hp _ (refinement_inversion hr hi hα) Y hY
  refine ⟨a, ha, x X + b, fun z => ?_⟩
  rw [P.parabolicRefinementParameter_apply, h]
  ring

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
