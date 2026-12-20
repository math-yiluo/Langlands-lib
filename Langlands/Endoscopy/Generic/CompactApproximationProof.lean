import Langlands.Endoscopy.Generic.CompactApproximation
import Langlands.Analysis.Local.CompactFactorizationHaar

/-! # Separation by Whittaker functionals on compact types -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Hecke MeasureTheory Filter Whittaker

universe g v

namespace CompactType
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] {μ : Measure G}

private theorem left (C : CompactType μ) (k : C.K) :
    TestFunction.leftTranslate (k : G) C.f = (C.η k : ℂ) • C.f := by
  apply TestFunction.ext
  intro x
  change C.f ((k : G)⁻¹ * x) = (C.η k : ℂ) * C.f x
  by_cases hx : x ∈ C.K
  · let y : C.K := ⟨x, hx⟩
    change C.f ((k⁻¹ * y : C.K) : G) = (C.η k : ℂ) * C.f y
    rw [C.on_group (k⁻¹ * y), C.on_group y, map_mul, map_inv]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv]
    ring
  · have hkx : (k : G)⁻¹ * x ∉ C.K := fun h => hx (by
      simpa using C.K.mul_mem k.property h)
    rw [C.off_group _ hkx, C.off_group _ hx, mul_zero]

omit [IsTopologicalGroup G] in
private theorem right (C : CompactType μ) (k : C.K) (x : G) :
    C.f x = (C.η k : ℂ) * C.f (x * k.val) := by
  by_cases hx : x ∈ C.K
  · let y : C.K := ⟨x, hx⟩
    change C.f y = (C.η k : ℂ) * C.f ((y * k : C.K) : G)
    rw [C.on_group y, C.on_group (y * k), map_mul, Units.val_mul, mul_inv_rev]
    field_simp
  · have hkx : x * k.val ∉ C.K := fun h => hx (by
      simpa using C.K.mul_mem h (C.K.inv_mem k.property))
    rw [C.off_group _ hx, C.off_group _ hkx, mul_zero]

variable [BorelSpace G] [μ.IsHaarMeasure]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)

private theorem inSpace (C : CompactType μ) (w : V) :
    integratedAction μ ρ hρ C.f w ∈ C.space ρ := by
  intro k
  rw [← integratedAction_leftTranslate μ ρ hρ (k : G), C.left k, map_smul]
  rfl

private theorem eval (C : CompactType μ) (w : V) (L : Module.Dual ℂ V)
    (h : ∀ k : C.K, L (ρ k w) = (C.η k : ℂ) * L w) :
    L (integratedAction μ ρ hρ C.f w) = L w := by
  have hp : 0 < μ (C.K : Set G) := C.K.isOpen.measure_pos μ ⟨1, C.K.one_mem⟩
  have hv : (μ.real (C.K : Set G) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hp.ne' C.compact.measure_lt_top.ne).ne'
  rw [integratedAction_dual]
  let a := (μ.real (C.K : Set G) : ℂ)⁻¹ * L w
  have hi : (fun x : G => C.f x * L (ρ x w)) = (C.K : Set G).indicator (fun _ => a) := by
    funext x
    by_cases hx : x ∈ C.K
    · rw [Set.indicator_of_mem hx, C.on_group ⟨x, hx⟩, h ⟨x, hx⟩]
      simp only [a, mul_assoc, inv_mul_cancel_left₀ (Units.ne_zero _)]
    · rw [Set.indicator_of_notMem hx, C.off_group x hx, zero_mul]
  rw [hi, integral_indicator_const _ C.K.isOpen.measurableSet, Complex.real_smul]
  exact mul_inv_cancel_left₀ hv _

private theorem retract (C : CompactType μ) (w : V) (hw : w ∈ C.space ρ) :
    integratedAction μ ρ hρ C.f w = w := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, sub_eq_zero]
  apply C.eval ρ hρ w L
  intro k
  rw [hw k, map_smul, smul_eq_mul]

variable [T2Space G] [LocallyCompactSpace G] [μ.Regular]

private theorem transform (C : CompactType μ) (w : V) (k : C.K) :
    integratedAction μ ρ hρ C.f (ρ k w) = (C.η k : ℂ) • integratedAction μ ρ hρ C.f w := by
  have hm : MeasurePreserving (MeasurableEquiv.mulRight (k : G)) μ μ :=
    ⟨(MeasurableEquiv.mulRight _).measurable,
      CompactFactorization.map_mul_right_eq_self_of_mem μ C.K.toSubgroup C.compact k.property⟩
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul, integratedAction_dual,
    integratedAction_dual, ← hm.integral_comp' (fun x => C.f x * L (ρ x w)),
    ← integral_const_mul]
  congr 1
  funext x
  change C.f x * L (ρ x (ρ k w)) = (C.η k : ℂ) * (C.f (x * k.val) * L (ρ (x * k.val) w))
  rw [map_mul, Module.End.mul_apply, ← mul_assoc, ← C.right]

private theorem middle (C D E : CompactType μ)
    (hf : ∀ k : D.K, ∃ (u : E.K) (h : C.K), (k : G) = u.val * h.val ∧
      D.η k = E.η u * C.η h) (w : V) (hw : w ∈ C.space ρ) :
    integratedAction μ ρ hρ E.f (integratedAction μ ρ hρ D.f w) =
      integratedAction μ ρ hρ E.f w := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, sub_eq_zero]
  apply D.eval ρ hρ w (L.comp (integratedAction μ ρ hρ E.f))
  intro k
  obtain ⟨u, h, hk, hη⟩ := hf k
  rw [hk, hη, map_mul, Module.End.mul_apply, hw h, map_smul,
    LinearMap.comp_apply, map_smul, E.transform ρ hρ, map_smul, map_smul, LinearMap.comp_apply,
    smul_eq_mul, smul_eq_mul, Units.val_mul]
  ring

omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
private theorem adjacent (C D : CompactType μ)
    (h : ∃ a : ℂ, a ≠ 0 ∧ TestFunction.convolution μ C.f
      (TestFunction.convolution μ D.f C.f) = a • C.f)
    (w : V) (hw : w ∈ C.space ρ) (hne : w ≠ 0) :
    integratedAction μ ρ hρ D.f w ≠ 0 := by
  intro hzero
  obtain ⟨a, ha, h⟩ := h
  have he := congrArg (fun f => integratedAction μ ρ hρ f w) h
  simp only [integratedAction_convolution, map_smul, LinearMap.smul_apply,
    C.retract ρ hρ w hw, hzero, map_zero] at he
  exact smul_ne_zero ha hne he.symm

variable (C : ℕ → CompactType μ)

private def eventualKernel : Submodule ℂ V where
  carrier := {w | ∀ᶠ m in atTop, integratedAction μ ρ hρ (C m).f w = 0}
  zero_mem' := Eventually.of_forall fun _ => map_zero _
  add_mem' := by
    intro w z hw hz
    exact (Eventually.and hw hz).mono fun _ ⟨h, h'⟩ => by rw [map_add, h, h', add_zero]
  smul_mem' := by
    intro a w hw
    exact Eventually.mono hw fun _ h => by rw [map_smul, h, smul_zero]

private theorem nonzero (hs : Stable C) :
    ∀ᶠ n in atTop, ∀ w ∈ (C n).space ρ, w ≠ 0 → w ∉ eventualKernel ρ hρ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs
  filter_upwards [eventually_ge_atTop N] with n hn
  intro w hw hne hker
  have h : ∀ m ≥ n, integratedAction μ ρ hρ (C m).f w ≠ 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rwa [(C n).retract ρ hρ w hw]
    | succ m hm ih =>
      rw [← middle ρ hρ (C n) (C m) (C (m+1))
        ((hN n hn).1 m hm (m+1) (Nat.le_succ _)) w hw]
      exact adjacent ρ hρ (C m) (C (m+1)) (hN m (hn.trans hm)).2 _
        ((C m).inSpace ρ hρ w) ih
  obtain ⟨m, hm, hzero⟩ := ((eventually_ge_atTop n).and hker).exists
  exact h m hm hzero

variable {U : Subgroup G} {χ : U →* ℂˣ}

private theorem quotientFunctional (ha : Approximates C U χ)
    (L : Module.Dual ℂ (V ⧸ eventualKernel ρ hρ C)) :
    L.comp (eventualKernel ρ hρ C).mkQ ∈ functionals U χ ρ := by
  intro u w
  let S := eventualKernel ρ hρ C
  have hw : ρ u w - (χ u : ℂ) • w ∈ S := by
    apply (ha.1 u).mono
    rintro m ⟨k, hk, hη⟩
    rw [map_sub, map_smul, ← hk, (C m).transform ρ hρ w k, hη, sub_self]
  have h : S.mkQ (ρ u w - (χ u : ℂ) • w) = 0 := Submodule.Quotient.mk_eq_zero S |>.mpr hw
  rw [map_sub, sub_eq_zero, map_smul] at h
  change L (S.mkQ (ρ u w)) = (χ u : ℂ) * L (S.mkQ w)
  rw [h, map_smul, smul_eq_mul]

include hρ in
private theorem separates (ha : Approximates C U χ) (hs : Stable C) :
    ∀ᶠ n in atTop, ∀ w ∈ (C n).space ρ,
      (∀ ℓ : functionals U χ ρ, ℓ.val w = 0) → w = 0 := by
  filter_upwards [nonzero ρ hρ C hs] with n hn
  intro w hw hz
  by_contra hne
  let S := eventualKernel ρ hρ C
  have h : S.mkQ w ≠ 0 := fun e => hn w hw hne ((Submodule.Quotient.mk_eq_zero S).mp e)
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℂ h
  have e : L (S.mkQ w) = 0 := hz ⟨L.comp S.mkQ, quotientFunctional ρ hρ C ha L⟩
  exact one_ne_zero (hL.symm.trans e)

omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
private theorem recovers (ha : Approximates C U χ) (w : V) :
    ∀ᶠ n in atTop, ∀ ℓ : functionals U χ ρ,
      ℓ.val (integratedAction μ ρ hρ (C n).f w) = ℓ.val w := by
  obtain ⟨H, hH⟩ := hρ w
  filter_upwards [ha.2 H] with n hn
  intro ℓ
  apply (C n).eval ρ hρ w ℓ.val
  intro k
  obtain ⟨u, h, hk, hη⟩ := hn k
  have hh : ρ h w = w := hH h
  rw [hk, hη, map_mul, Module.End.mul_apply, hh, ℓ.property u w]

end CompactType

open CompactType in
theorem compactApproximation : CompactApproximationStatement.{g,v} := by
  intro G _ _ _ _ _ _ _ _ μ _ _ V _ _ ρ hρ U χ C ha hs
  exact ⟨fun n => inSpace ρ hρ (C n), fun n => retract ρ hρ (C n),
    separates ρ hρ C ha hs, recovers ρ hρ C ha⟩

end Langlands.Endoscopy.Generic
