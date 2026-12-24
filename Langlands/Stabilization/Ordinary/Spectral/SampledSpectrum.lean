import Langlands.Stabilization.Ordinary.Spectral.CharacterSamples

/-! # Local spectral data from character evaluations on pure products -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 600000

open MeasureTheory
open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

section Fourier

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The orbital and multiplier hypotheses on one component at one height.
The linear spectral transform is fixed independently of the other places. -/
def OrbitalSpectrum (D A : Submodule ℂ E) {X : Type} (φ : A →ₗ[ℂ] X → ℂ) : Prop :=
  ∃ (T W I : Type) (_ : Group T) (_ : TopologicalSpace T) (_ : IsTopologicalGroup T)
    (_ : LocallyCompactSpace T) (_ : PreconnectedSpace T) (_ : MeasurableSpace T)
    (_ : BorelSpace T) (μ : Measure T) (_ : μ.IsHaarMeasure) (_ : μ.InnerRegular)
    (_ : Group W) (_ : Fintype W) (_ : MulAction W X) (_ : Fintype I)
    (J : I → A →ₗ[ℂ] ℂ) (e : T → X) (ρ : I → T → ℂ)
    (χ : X → ℂ) (B : Subalgebra ℂ (X → ℂ)),
    (∀ f : A, (∀ i, J i f = 0) → (f : E) ∈ D) ∧
    (∀ i, FourierDensity μ e φ (J i) (ρ i)) ∧ Torus.AffineCharacters W χ e ∧
    (∀ w : W, (fun x => χ (w • x)) ∈ B) ∧ (∀ w : W, (fun x => (χ (w • x))⁻¹) ∈ B) ∧
    ∀ f, ∀ q ∈ B, (∀ (w : W) x, q (w • x) = q x) → ∃ g, φ g = φ f * q

variable {D A : Submodule ℂ E} {X : Type} {φ : A →ₗ[ℂ] X → ℂ}

theorem OrbitalSpectrum.localSpectrum (h : OrbitalSpectrum D A φ) {L : E →ₗ[ℂ] ℂ}
    (hl : ∃ s : Finset X, ∀ f : A, (∀ x ∈ s, φ f x = 0) → L f = 0) :
    LocalSpectrum D A L := by
  obtain ⟨s, hs⟩ := hl
  let ev : s → A →ₗ[ℂ] ℂ := fun x => (LinearMap.proj x.val).comp φ
  have hk : ⨅ x, LinearMap.ker (ev x) ≤ LinearMap.ker (L.comp A.subtype) := by
    intro f hf
    exact LinearMap.mem_ker.mpr (hs f fun x hx =>
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hf ⟨x, hx⟩))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (mem_span_of_iInf_ker_le_ker hk)
  obtain ⟨T, W, I, _, _, _, _, _, _, _, μ, _, _, _, _, _, _, J, e, ρ,
    χ, B, hj, horb, ha, hχ, hi, hm⟩ := h
  refine ⟨X, T, W, I, s, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, μ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, J, e, φ, ρ,
    Subtype.val, c, χ, B, hj, horb, ?_, ha, hχ, hi, hm⟩
  intro f
  change (L.comp A.subtype) f = _
  rw [← hc, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- Intermediate sums only require the union of the sample sets of their
summands. There is no uniform bound on the number of samples required. -/
theorem OrbitalSpectrum.of_span (h : OrbitalSpectrum D A φ)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {L : Y →ₗ[ℂ] ℂ} {ι : Type*}
    {p : ι → E →ₗ[ℂ] Y}
    (hp : ∀ i, ∃ s : Finset X, ∀ f : A, (∀ x ∈ s, φ f x = 0) → L (p i f) = 0)
    {u : E →ₗ[ℂ] Y} (hu : u ∈ Submodule.span ℂ (Set.range p)) :
    LocalSpectrum D A (L.comp u) := by
  apply h.localSpectrum
  let N : Submodule ℂ (E →ₗ[ℂ] Y) :=
    { carrier := {v | ∃ s : Finset X, ∀ f : A, (∀ x ∈ s, φ f x = 0) → L (v f) = 0}
      zero_mem' := ⟨∅, fun _ _ => map_zero L⟩
      add_mem' := by
        rintro v w ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨s ∪ t, fun f hf => ?_⟩
        rw [LinearMap.add_apply, map_add, hs f (fun x hx => hf x (Finset.mem_union_left _ hx)),
          ht f (fun x hx => hf x (Finset.mem_union_right _ hx)), add_zero]
      smul_mem' := by
        rintro c v ⟨s, hs⟩
        refine ⟨s, fun f hf => ?_⟩
        rw [LinearMap.smul_apply, map_smul, hs f hf, smul_zero] }
  have hn : Submodule.span ℂ (Set.range p) ≤ N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hp i
  exact hn hu

end Fourier

namespace DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers

universe w u z
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,z} A) {i : ι} {M : (A.site i).data.Level}
  {B : Type*} [DecidableEq B] {H : B → Type*} [∀ v, AddCommGroup (H v)]
  [∀ v, Module ℂ (H v)] {Δ : Type*} {p : MultilinearMap ℂ H M.Tests}
  {allowed : (∀ v, H v) → Prop} {R : Δ → M.Tests →ₗ[ℂ] ℂ}

/-- Fix a component transform first. The samples of the discrete characters
may depend on every other factor of the pure product. -/
def ComponentSamples (Q : ProductConditions p allowed R) (ω : P.Ω i) (t : ℝ) : Prop :=
  ∀ v, v ≠ Q.b → ∀ U ∈ Q.par v, ∃ (X : Type) (φ : U →ₗ[ℂ] X → ℂ),
    OrbitalSpectrum (Q.D v) U φ ∧
    ∀ f, P.Sampled φ ω i id t (fun y : U => extend M (p.toLinearMap f v y.val))

variable {P} {Q : ProductConditions p allowed R} {ω : P.Ω i} {t : ℝ}

theorem ComponentSamples.spectra (h : P.ComponentSamples Q ω t) :
    Q.Spectra (P.differenceForm i t M ω) ∧
    ∀ hq, Q.Spectra (P.stableForm i hq t M ω) := by
  constructor
  · intro v hv u hu U hU
    obtain ⟨X, φ, horb, hf⟩ := h v hv U hU
    refine horb.of_span (p := fun f => p.toLinearMap f v) (fun f => ?_) hu
    obtain ⟨s, hs⟩ := (hf f).comparisons (M := M) (b := fun y : U => p.toLinearMap f v y.val)
    with_reducible exact ⟨s, fun y hy => (hs y hy).1⟩
  · intro hq v hv u hu U hU
    obtain ⟨X, φ, horb, hf⟩ := h v hv U hU
    refine horb.of_span (p := fun f => p.toLinearMap f v) (fun f => ?_) hu
    obtain ⟨s, hs⟩ := (hf f).comparisons (M := M) (b := fun y : U => p.toLinearMap f v y.val)
    with_reducible exact ⟨s, fun y hy => (hs y hy).2 hq⟩

end DiscreteInduction.Diagram.Parameters

end Langlands.Stabilization.Ordinary.Spectral
