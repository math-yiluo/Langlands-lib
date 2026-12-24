import Langlands.Stabilization.Ordinary.Spectral.UniformProfiles
import Langlands.Stabilization.Ordinary.Spectral.CharacterSamples

/-! # Sampling individual discrete characters on fixed local components -/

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
variable {F : Type} [Field F] [NumberField F] {E X : Type*}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

/-- A finite local character expansion. Each character is allowed to have
its own evaluation points and coefficients. -/
def PointExpansion (φ : E → X → ℂ) (d : E → ℂ) : Prop :=
  ∃ (s : Finset X) (c : X → ℂ), ∀ f, d f = ∑ x ∈ s, c x * φ f x

namespace Site

variable (Y : Site.{w} F) {t : ℝ} {φ : E → X → ℂ} {a : E → Y.Test}

/-- It suffices that all transform values can also be realized with common
profiles. No compact bound is imposed on the original variable tests. -/
theorem finite_samples (J : Set (Y.data.Support t))
    (hp : ∀ j, (Y.data.component j).FiniteProfiles t)
    (hr : ∃ r : E → E, (∀ f, φ (r f) = φ f) ∧ Y.CommonProfiles (a ∘ r))
    (he : ∀ π ∈ J, PointExpansion φ (fun f => character Y.data (Y.data.tag π) (a f))) :
    ∃ s : Finset X, ∀ f, (∀ x ∈ s, φ f x = 0) →
      ∀ π ∈ J, character Y.data (Y.data.tag π) (a f) = 0 := by
  obtain ⟨r, hr, ha⟩ := hr
  let U := {π : Y.data.Support t | ∃ f, character Y.data (Y.data.tag π) (a (r f)) ≠ 0}
  have hu : U.Finite := Y.finite_family_support ha t hp
  let K := U ∩ J
  let _ : Fintype K := (hu.inter_of_left J).fintype
  choose s c hc using fun π : K => he π.val π.property.2
  refine ⟨Finset.univ.biUnion s, fun f hf π hπ => ?_⟩
  by_cases hv : π ∈ U
  · let j : K := ⟨π, hv, hπ⟩
    refine (hc j f).trans (Finset.sum_eq_zero fun x hx => ?_)
    rw [hf x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩), mul_zero]
  · obtain ⟨l, d, hd⟩ := he π hπ
    have hz : character Y.data (Y.data.tag π) (a (r f)) = 0 :=
      Classical.byContradiction fun hn => hv ⟨f, hn⟩
    have heq := (hd (r f)).symm.trans hz
    rw [hr] at heq
    exact (hd f).trans heq

end Site

namespace Diagram

variable {ι : Type u} (A : Diagram.{w,u} F ι)

/-- An admissible set of places controlling ramification of every transfer
in the family of tests. -/
def CommonPlaces (i : ι) (a : E → (A.site i).Test) : Prop :=
  ∃ V, (A.site i).S.IsAdmissible V ∧ DenseInertiaOutside (A.site i).S V ∧
    ∀ f (c : ProperClass (A.site i).S),
      c.val ∉ Set.range (Setting.EellOutside.toEell (S := (A.site i).S) (V := V)) →
      (A.link i c).valid.transferMap (a f) = 0

theorem CommonPlaces.finite {A : Diagram.{w,u} F ι} {i : ι} {a : E → (A.site i).Test}
    (h : A.CommonPlaces i a) : {c | ∃ f, c ∈ A.active i (a f)}.Finite := by
  obtain ⟨V, hv, hd, hx⟩ := h
  let _ := A.finite F (A.site i).S V hv hd
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
    (Set.finite_range (Setting.EellOutside.toEell (S := (A.site i).S) (V := V)))
  rintro c ⟨f, hf⟩
  exact Classical.byContradiction fun hn => (A.mem_active i (a f) c).mp hf (hx f c hn)

namespace Parameters

variable {A} (P : Parameters.{w,u,z} A) {Λ : Type v}

/-- Conditions on a class of families closed under lifts of active proper
transfers. The grouping and radius can change at every step. -/
structure ProfileDescent (φ : E → X → ℂ) (ω : Λ)
    (Good : ∀ i, (P.Ω i → Λ) → ℝ → (E → (A.site i).Test) → Prop) : Prop where
  profiles : ∀ i p t a, Good i p t a → ∀ j, ((A.site i).data.component j).FiniteProfiles t
  realize : ∀ i p t a, Good i p t a →
    ∃ r : E → E, (∀ f, φ (r f) = φ f) ∧ (A.site i).CommonProfiles (a ∘ r)
  expansion : ∀ i p t a, Good i p t a → ∀ π : (A.site i).data.Support t,
    label (fun j => p ∘ P.coord i j) π = ω →
    PointExpansion φ (fun f => character (A.site i).data ((A.site i).data.tag π) (a f))
  places : ∀ i p t a, Good i p t a → A.CommonPlaces i a
  lower : ∀ i p t a, Good i p t a → P.SliceNull i p ω t
  lift : ∀ i p t a, Good i p t a → ∀ c, (∃ f, c ∈ A.active i (a f)) →
    ∃ g : E → (A.site (A.next i c)).Test,
      (∀ f, (A.link i c).levels.kernel.mkQ (g f) = (A.link i c).valid.transferMap (a f)) ∧
      Good (A.next i c) (p ∘ P.push i c) (t + (A.link i c).shift) g

variable {P} {φ : E → X → ℂ} {ω : Λ}
  {Good : ∀ i, (P.Ω i → Λ) → ℝ → (E → (A.site i).Test) → Prop}

theorem ProfileDescent.sampled (h : P.ProfileDescent φ ω Good)
    {i : ι} {p : P.Ω i → Λ} {t : ℝ} {a : E → (A.site i).Test} (ha : Good i p t a) :
    P.Sampled φ ω i p t a := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    obtain ⟨s, hs⟩ := (A.site i).finite_samples
      {π : (A.site i).data.Support t | label (fun j => p ∘ P.coord i j) π = ω}
      (h.profiles i p t a ha) (h.realize i p t a ha) (h.expansion i p t a ha)
    have hc := (h.places i p t a ha).finite
    choose g hg hg' using fun c : hc.toFinset =>
      h.lift i p t a ha c.val (hc.mem_toFinset.mp c.property)
    refine .mk s hs hc.toFinset (fun f _ c hcf => hc.mem_toFinset.mpr ⟨f, hcf⟩)
      (h.lower i p t a ha) g hg ?_
    intro c
    exact ih (A.next i c.val) (A.decrease i c.val) (hg' c)

end Parameters

end Diagram

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
