import Langlands.Covering.KazhdanPatterson.KPTraceLevelConvolution
import Langlands.Covering.KazhdanPatterson.KPCuspidalFixedNormTraceStatement
import Langlands.Representation.Character.CornerTrace

/-! # The anti-genuine indicator on a lifted level -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure HarmonicAnalysis HarmonicAnalysis.Distribution

variable {Y A : Type*} [Group Y] [CommGroup A] {j : A →* Y} {ε : A →* ℂˣ}
  {f : Y → ℂ}

theorem kpTraceLevelUnit.change {L : Subgroup Y} (hf : kpTraceLevelUnit L j ε⁻¹ f)
    {G B : Type*} [Group G] [CommGroup B] (e : G ≃* Y) (a : A ≃* B)
    (k : B →* G) (η : B →* ℂˣ) (M : Subgroup G) (he : ∀ x, e x ∈ L ↔ x ∈ M)
    (hj : ∀ b, e.symm (j b) = k (a b)) (hc : ∀ b, η (a b) = ε b) :
    kpTraceLevelUnit M k η⁻¹ (f ∘ e) := by
  refine ⟨?_,fun x hx => hf.2.1 _ ((he x).mpr hx),?_⟩
  · intro b x
    obtain ⟨b,rfl⟩ := a.surjective b
    rw [Function.comp_apply, map_mul, ← hj, e.apply_symm_apply, hf.1,
      MonoidHom.inv_apply, MonoidHom.inv_apply, hc, Function.comp_apply]
  · intro x hx
    obtain ⟨b,y,hy,heq⟩ := hf.2.2 (e x) hx
    refine ⟨a b,e.symm y,(he _).mp (by rwa [e.apply_symm_apply]),?_⟩
    rw [← hj, ← map_mul, ← heq, e.symm_apply_apply]

variable [Fintype A] [TopologicalSpace Y] [IsTopologicalGroup Y]
  (j : A →* Y) (ε : A →* ℂˣ) (L : OpenSubgroup Y) (hL : IsCompact (L : Set Y))

/-- Sum of the coefficient translates of the level indicator with genuine weights. -/
def kpTraceLevelIndicator : SchwartzBruhat Y :=
  (Fintype.card A : ℂ) • antiGenuineProjection j ε (Hecke.TestFunction.subgroupIndicator L hL)

theorem kpTraceLevelIndicator_eq (hε : Function.Injective ε)
    (hf : kpTraceLevelUnit L.toSubgroup j ε⁻¹ f) (x : Y) :
    kpTraceLevelIndicator j ε L hL x = f x := by
  have hcard : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have eval (y : Y) : kpTraceLevelIndicator j ε L hL y =
      ∑ a, (ε a : ℂ) * (L : Set Y).indicator (fun _ => (1 : ℂ)) (j a * y) := by
    change (Fintype.card A : ℂ) * antiGenuineProjection j ε (Hecke.TestFunction.subgroupIndicator L hL) y = _
    rw [antiGenuineProjection_apply, mul_inv_cancel_left₀ hcard]
    rfl
  by_cases hx : f x = 0
  · rw [eval,hx]
    apply Finset.sum_eq_zero
    intro a _
    have hn : j a * x ∉ (L : Set Y) := by
      intro h
      have hh := hf.2.1 _ h
      rw [hf.1,hx,mul_zero] at hh
      exact zero_ne_one hh
    rw [Set.indicator_of_notMem hn, mul_zero]
  obtain ⟨b,y,hy,rfl⟩ := hf.2.2 x hx
  have hu : kpTraceLevelIndicator j ε L hL y = 1 := by
    rw [eval, Finset.sum_eq_single 1]
    · rw [map_one, map_one, one_mul, Set.indicator_of_mem (show y ∈ (L : Set Y) from hy),
        Units.val_one, one_mul]
    · intro a _ ha
      have hn : j a * y ∉ (L : Set Y) := by
        intro h
        have hh := hf.2.1 _ h
        rw [hf.1,hf.2.1 _ hy,mul_one,MonoidHom.inv_apply] at hh
        apply ha
        apply hε
        rw [map_one, ← inv_eq_one]
        exact Units.ext hh
      rw [Set.indicator_of_notMem hn,mul_zero]
    · simp
  rw [hf.1, MonoidHom.inv_apply, hf.2.1 _ hy, ← hu]
  change (Fintype.card A : ℂ) * antiGenuineProjection j ε _ (j b * y) =
    _ * ((Fintype.card A : ℂ) * antiGenuineProjection j ε _ y)
  rw [isAntiGenuine_antiGenuineProjection, mul_left_comm]

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure Y) [μ.IsHaarMeasure]

theorem kpTraceLevelIndicator_distribution {U : Type*} [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ Y U) (ha : IsAdmissible π)
    (hg : ∀ b x, π (j b) x = (ε b : ℂ) • x)
    (hd : Module.finrank ℂ (fixedVectors π L.toSubgroup) = 1) :
    Character.distribution μ π ha (kpTraceLevelIndicator j ε L hL) =
      (Fintype.card A : ℂ) * μ.real (L : Set Y) := by
  rw [kpTraceLevelIndicator, map_smul, smul_eq_mul, distribution_antiGenuineProjection μ π ha _ _ hg,
    Character.distribution_subgroupIndicator, hd, Nat.cast_one, mul_one]

include hL in
omit [TotallyDisconnectedSpace Y] [IsTopologicalGroup Y] [T2Space Y] [LocallyCompactSpace Y] [BorelSpace Y] in
theorem kpTraceLevelIndicator_scale_ne_zero (b : ℂ) (hb : b ≠ 0) :
    b * ((Fintype.card A : ℂ) * μ.real (L : Set Y)) ≠ 0 := by
  have h₁ : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h₂ : μ.real (L : Set Y) ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨L.isOpen.measure_ne_zero μ ⟨1,L.one_mem⟩, hL.measure_ne_top⟩
  exact mul_ne_zero hb (mul_ne_zero h₁ (Complex.ofReal_ne_zero.mpr h₂))

end Langlands.KazhdanPatterson
