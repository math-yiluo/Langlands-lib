import Langlands.Stabilization.Ordinary.Spectral.LaurentSamples
import Langlands.Stabilization.Ordinary.Spectral.ProfileSamples
import Langlands.Stabilization.Ordinary.Spectral.VisibleClasses

/-! # Finite sampling of discrete slices from bounded local expansions -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

open AdelicDiscrete DiscretePowers

universe w u z v
variable {F : Type} [Field F] [NumberField F] {E : Type*} {I : Type} [Fintype I]

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

namespace Site

variable (Y : Site.{w} F) {t : ℝ} {φ : E → (I → ℂˣ) → ℂ} {a : E → Y.Test}

/-- Individual finite visibility at the given radius and a common bound
on expansion lengths give simultaneous sampling on a subset of the support. -/
theorem laurent_samples (J : Set (Y.data.Support t))
    (hp : ∀ j, (Y.data.component j).FiniteProfiles t)
    (hl : ∀ f, φ f ∈ Torus.laurentAlgebra I)
    (he : ∃ n, ∀ π ∈ J, Torus.EvaluationSum φ n
      (fun f => character Y.data (Y.data.tag π) (a f))) :
    ∃ s : Finset (I → ℂˣ), ∀ f, (∀ x ∈ s, φ f x = 0) →
      ∀ π ∈ J, character Y.data (Y.data.tag π) (a f) = 0 := by
  obtain ⟨n, hn⟩ := he
  let e : J ↪ Y.data.Support t := Function.Embedding.subtype _
  let D (j : J) (f : E) := character Y.data (Y.data.tag j.val) (a f)
  have hf (f : E) : (Function.support fun j => D j f).Finite :=
    Y.locallyFinite_of_profiles e hp (a f)
  obtain ⟨s, hs⟩ := Torus.EvaluationSum.finite_samples (D := D) (n := n) hl
    (fun j => hn j.val j.property) hf
  exact ⟨s, fun f h π hπ => hs f h ⟨π, hπ⟩⟩

end Site

namespace Diagram.Parameters

variable {ι : Type u} {A : Diagram.{w,u} F ι} (P : Parameters.{w,u,z} A) {Λ : Type v}

/-- Expansion lengths are bounded separately at each family in the descent.
The same Laurent transform parametrizes all the families. -/
structure LaurentDescent (φ : E → (I → ℂˣ) → ℂ) (ω : Λ)
    (Good : ∀ i, (P.Ω i → Λ) → ℝ → (E → (A.site i).Test) → Prop) : Prop where
  profiles : ∀ i p t a, Good i p t a → ∀ j, ((A.site i).data.component j).FiniteProfiles t
  expansion : ∀ i p t a, Good i p t a → ∃ n, ∀ π : (A.site i).data.Support t,
    label (fun j => p ∘ P.coord i j) π = ω → Torus.EvaluationSum φ n
      (fun f => character (A.site i).data ((A.site i).data.tag π) (a f))
  places : ∀ i p t a, Good i p t a → A.CommonPlaces i a
  lower : ∀ i p t a, Good i p t a → P.SliceNull i p ω t
  lift : ∀ i p t a, Good i p t a → ∀ c, (∃ f, c ∈ A.active i (a f)) →
    ∃ g : E → (A.site (A.next i c)).Test,
      (∀ f, (A.link i c).levels.kernel.mkQ (g f) = (A.link i c).valid.transferMap (a f)) ∧
      Good (A.next i c) (p ∘ P.push i c) (t + (A.link i c).shift) g

variable {P} {φ : E → (I → ℂˣ) → ℂ} {ω : Λ}
  {Good : ∀ i, (P.Ω i → Λ) → ℝ → (E → (A.site i).Test) → Prop}

theorem LaurentDescent.sampled (h : P.LaurentDescent φ ω Good)
    (hl : ∀ f, φ f ∈ Torus.laurentAlgebra I)
    {i : ι} {p : P.Ω i → Λ} {t : ℝ} {a : E → (A.site i).Test} (ha : Good i p t a) :
    P.Sampled φ ω i p t a := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    obtain ⟨s, hs⟩ := (A.site i).laurent_samples (a := a)
      {π : (A.site i).data.Support t | label (fun j => p ∘ P.coord i j) π = ω}
      (h.profiles i p t a ha) hl (h.expansion i p t a ha)
    have hc := (h.places i p t a ha).finite
    choose g hg hg' using fun c : hc.toFinset =>
      h.lift i p t a ha c.val (hc.mem_toFinset.mp c.property)
    refine .mk s hs hc.toFinset (fun f _ c hcf => hc.mem_toFinset.mpr ⟨f, hcf⟩)
      (h.lower i p t a ha) g hg ?_
    intro c
    exact ih (A.next i c.val) (A.decrease i c.val) (hg' c)

end Diagram.Parameters

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
