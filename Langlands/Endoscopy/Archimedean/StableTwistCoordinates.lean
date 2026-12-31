import Langlands.Endoscopy.Archimedean.TwistedSpectralCoefficients
import Langlands.Endoscopy.Archimedean.FiniteTypeTransfer

/-! # Stable coordinates from imaginary trace data -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Archimedean.CompactTransfer
open PW PW.Levi PW.Levi.Characters

universe u v h y l i b c z w a e r

/-- Imaginary evaluations on tests detecting the orbital kernel, with finite
expansions in ordinary coordinates of the specified type. -/
structure StableTwists (B : Target.{u,v}) (H : Type h) (V : Type y) [Group H] [MulAction H V] where
  ordinary : TraceModel.{u,v,y,l,i,b,c,z,w,a,e} B.toTests (Orbits H V)
  Index : Type r
  dim : Index → ℕ
  ν : Index → Orbits H V
  raw : ∀ j, imaginary (dim j) → B.test →ₗ[ℂ] ℂ
  detects : ∀ f, f ∈ B.ker ↔ ∀ j t, raw j t f = 0
  expands : ∀ j, ∃ F : Parameter (dim j) → B.test → ℂ,
    Expansion ordinary.C ordinary.Φ (ν j) F ∧ ∀ t : imaginary (dim j), ∀ f, raw j t f = F t.val f

namespace StableTwists

variable {B : Target} {H V : Type*} [Group H] [MulAction H V] (D : StableTwists B H V)

abbrev Point := Σ j, Parameter (D.dim j)

abbrev Transform := B.Stable →ₗ[ℂ] (D.Point → ℂ)

/-- Entire on each stable class, with the prescribed values on tests. -/
def Realizes (Ψ : D.Transform) : Prop :=
  (∀ j f, Differentiable ℂ (fun z => Ψ f ⟨j,z⟩)) ∧
    ∀ j (t : imaginary (D.dim j)) f, Ψ (B.ker.mkQ f) ⟨j,t.val⟩ = D.raw j t f

/-- Only imaginary twists are used to test the spectral support of a class. -/
def Supported (s : Finset (Orbits H V)) (f : B.test) : Prop :=
  ∀ j, D.ν j ∉ s → ∀ t, D.raw j t f = 0

/-- The two conditions for the resulting coordinates to give a stable model. -/
def Compatible (Ψ : D.Transform) : Prop :=
  Function.Injective Ψ ∧ ∀ f (p : D.Point),
    (∀ x, D.ordinary.coords.label x = D.ν p.1 → D.ordinary.coords.transform f x = 0) →
      Ψ (B.ker.mkQ f) p = 0

def model (Ψ : D.Transform) (h : D.Compatible Ψ) : StableModel B H V where
  ordinary := D.ordinary
  Point := D.Point
  ν p := D.ν p.1
  Ψ := Ψ
  injective := h.1
  projection := h.2

end StableTwists

/-- Imaginary evaluations determine the entire coordinates on the stable
quotient. Uniform compact bounds can be tested using only imaginary twists. -/
def StableTwistCoordinatesStatement : Prop :=
  ∀ {B : Target.{u,v}} {H : Type h} {V : Type y} [Group H] [MulAction H V]
    (D : StableTwists.{u,v,h,y,l,i,b,c,z,w,a,e,r} B H V),
    (∃! Ψ, D.Realizes Ψ) ∧
    (∀ Ψ, D.Realizes Ψ → D.Compatible Ψ ∧
      ∀ j, Expansion D.ordinary.C D.ordinary.Φ (D.ν j) (fun z f => Ψ (B.ker.mkQ f) ⟨j,z⟩)) ∧
    (∀ Ω, ∃ s, ∀ f, B.bounded Ω f → D.Supported s f) ∧
    ∀ s, ∃ Ω, ∀ f, D.Supported s f → B.Image Ω (B.ker.mkQ f)

end Langlands.Endoscopy.Archimedean.CompactTransfer
