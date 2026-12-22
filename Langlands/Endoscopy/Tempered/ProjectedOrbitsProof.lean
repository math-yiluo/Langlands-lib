import Langlands.Endoscopy.Tempered.ProjectedOrbitsStatement

/-! # Transporting matches under independent outer averages

The orbital sums are linear on the reference space, so averaging a test by an
automorphism averages a list with its transport. Matched pairs of tests therefore
stay matched after averaging on both sides, and the two independent target
averages correspond to the single outer average on the source. -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous TablePlace HarmonicAnalysis MeasureTheory Generic.ClassicalPacket

universe u v w i g r o a x c G V f h j

section
variable {L : Type g} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L] {μ : Measure L} [μ.IsHaarMeasure]

/-- Averaging a test by `a` averages the list with its transport by `a⁻¹`. -/
private theorem raw_average_move {A A' : Orbits (smoothSpace μ)} {a : L ≃ₜ* L}
    (ha : Measure.map a.symm μ = μ) (C : Orbits.Coordinates a.symm A A')
    (f : SchwartzBruhat L) :
    A.raw (outerAverage a f) = (2 : ℂ)⁻¹ * (A.raw f + A'.raw f) := by
  have h : A.form (Hecke.TestFunction.pullback a.symm.toHomeomorph f) = A'.raw f := by
    rw [Orbits.form_apply]
    exact C.raw_comp ha f
  rw [← Orbits.form_apply, outerAverage, map_smul, map_add, h, smul_eq_mul, Orbits.form_apply]

/-- Tests matched at every regular index remain matched after averaging the
source test by `a` and the target test by `b`. -/
private theorem average_move {K : Type j} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {ν : Measure K} [ν.IsHaarMeasure] {Γ : Type G}
    {A : Γ → Orbits (smoothSpace μ)} {B : Γ → Orbits (smoothSpace ν)}
    {a : L ≃ₜ* L} {b : K ≃ₜ* K} (H : CovariantOrbits A B a b)
    (f : SchwartzBruhat L) (s : SchwartzBruhat K)
    (hm : ∀ γ, (A γ).raw f = (B γ).raw s) (γ : Γ) :
    (A γ).raw (outerAverage a f) = (B γ).raw (outerAverage b s) := by
  obtain ⟨ha,hb,h⟩ := H
  obtain ⟨γ',⟨p⟩,⟨q⟩⟩ := h γ
  rw [raw_average_move ha p, raw_average_move hb q, hm γ, hm γ']
end

/-- In each admissible case the two successive source averages are the single
average by the involution `C`. -/
private theorem source_averages {L : Type g} [Group L] [TopologicalSpace L] {C a b : L ≃ₜ* L}
    (hi : Function.Involutive C)
    (h : (a = C ∧ (b = C ∨ b = .refl _)) ∨ (a = .refl _ ∧ b = C))
    (f : SchwartzBruhat L) : outerAverage b (outerAverage a f) = outerAverage C f := by
  have hid (s : SchwartzBruhat L) : outerAverage (.refl _) s = s := by
    ext x
    change (2 : ℂ)⁻¹ * (s x + s x) = s x
    ring
  rcases h with ⟨ha,hb | hb⟩ | ⟨ha,hb⟩ <;> subst a <;> subst b
  · ext x
    have hs (y : L) : C.symm y = C y := C.injective ((C.apply_symm_apply y).trans (hi y).symm)
    change (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (f x + f (C.symm x)) +
      (2 : ℂ)⁻¹ * (f (C.symm x) + f (C.symm (C.symm x)))) = (2 : ℂ)⁻¹ * (f x + f (C.symm x))
    rw [hs (C.symm x), C.apply_symm_apply]
    ring
  · rw [hid]
  · rw [hid]

theorem projectedOrbits : ProjectedOrbitsStatement.{u,v,w,i,g,r,o,a,x,c,G,V,f,h,j} := by
  intro P _ _ X N F D k T H J _ _ _ _ _ _ _ _ _ _ _ _ ν _ β c d matchTest e δ
    he hocc hd hi hc ho hf hp hv A B src tgt pureMatch pureMove connected a₁ a₂ hact h₁ h₂
  obtain ⟨φ, hφ⟩ := P.realizeAverage e hi ho hf
  have value (f : SchwartzBruhat P.H) (γ : T.Regular) :
      (T.transfer γ).value (φ f) = (A γ).raw (outerAverage P.c f) := by
    change (T.transfer γ).raw (D.space.eval (φ f)) = _
    rw [hφ]
    exact (src γ).raw_comp he _
  refine ⟨φ, ⟨e, he, hocc, fun f y => congrFun (hφ f) y⟩, δ, hp, hv, ?_, ?_⟩
  · intro f p hm γ
    obtain ⟨γ',⟨t⟩,ht⟩ := pureMove γ
    rw [value, raw_average_move hc t, pureMatch f p hm γ, pureMatch f p hm γ', ht p]
    have eq := (tgt γ).raw_comp hd (fun x => P.productTest p (β x).val)
    rw [← eq]
    have hcomp : (fun x => P.productTest p (β x).val) ∘ (δ.trans β.symm) =
        (fun y => P.productTest p (δ y).val) := by
      funext y
      change P.productTest p (β (β.symm (δ y))).val = _
      rw [β.apply_symm_apply]
    rw [hcomp]
    ring
  · intro f s hm γ
    rw [one_smul] at hm
    have h := average_move h₂ _ _ (average_move h₁ f s (connected f s hm)) γ
    rw [source_averages hi hact f] at h
    exact (value f γ).trans (h.trans ((tgt γ).raw_comp hd (projectPair c d s)).symm)

end Langlands.Endoscopy.Tempered
