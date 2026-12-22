import Langlands.Endoscopy.Archimedean.CompactTransfer
import Mathlib.Order.Preorder.Finite

/-! # Uniform compact type bounds by induction on discrete support -/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v a b c d

namespace Tests

variable (A : Tests.{u,v})

/-- The sum of isotypic spaces for the left compact action. -/
def leftPart (Ω : Finset A.Types) : Submodule ℂ (A.X → ℂ) :=
  ⨆ τ ∈ Ω, CompactSplitting.isotypicPart τ.rep A.left

/-- The sum for the right compact action. -/
def rightPart (Ω : Finset A.Types) : Submodule ℂ (A.X → ℂ) :=
  ⨆ τ ∈ Ω, CompactSplitting.isotypicPart τ.rep A.right

def bounded (Ω : Finset A.Types) (f : A.test) : Prop := A.HasTypes ↑Ω f

end Tests

/-- Data for interpolation on a single discrete inducing block. The order is
the order of lowest compact types and the two sides of a correcting test may
have different compact types. -/
structure Interpolation (A : Tests.{u,v}) (D : Spectrum.{a,b} A.test)
    [PartialOrder D.Label] where
  lower : ∀ δ : D.Label, (Set.Iic δ).Finite
  occurs : A.Types → Finset D.Label
  detects : ∀ Ω (f : A.test), f.val ∈ A.leftPart Ω → ∀ y, D.transform f y ≠ 0 →
    ∃ τ ∈ Ω, D.label y ∈ occurs τ
  lowest : D.Label → Finset A.Types
  right : D.Label → Finset A.Types
  below : ∀ δ τ, τ ∈ lowest δ → ∀ η ∈ occurs τ, η ≤ δ
  lift : ∀ δ (f : A.test), ∃ h : A.test,
    h.val ∈ A.leftPart (lowest δ) ∧ h.val ∈ A.rightPart (right δ) ∧
    ∀ y, D.label y = δ → D.transform h y = D.transform f y

namespace Interpolation

variable {A : Tests.{u,v}} {D : Spectrum.{a,b} A.test} [PartialOrder D.Label]
  (P : Interpolation A D)

/-- All inducing blocks below at least one member of the original support. -/
def closure (s : Finset D.Label) : Finset D.Label :=
  s.biUnion fun δ => (P.lower δ).toFinset

/-- A single compact type bound for every test with a given spectral bound. -/
def bound (s : Finset D.Label) : Finset A.Types :=
  (P.closure s).biUnion fun δ => P.lowest δ ∪ P.right δ

end Interpolation

/-- A locally finite relation between two descriptions of the discrete support.
Nonzero coordinates on each side require a related nonzero coordinate on the other. -/
structure SupportLink {E : Type*} [AddCommGroup E] [Module ℂ E]
    (D : Spectrum.{a,b} E) (S : Spectrum.{c,d} E) where
  relates : D.Label → S.Label → Prop
  forward : ∀ δ, {x | relates δ x}.Finite
  backward : ∀ x, {δ | relates δ x}.Finite
  readS : ∀ f x, S.transform f x ≠ 0 → ∃ y, relates (D.label y) (S.label x) ∧ D.transform f y ≠ 0
  readD : ∀ f y, D.transform f y ≠ 0 → ∃ x, relates (D.label y) (S.label x) ∧ S.transform f x ≠ 0

/-- Compact type bounds from one-block interpolation, passage to elliptic
coordinates, and descent to the stable projection. -/
def CompactInterpolationStatement : Prop :=
  (∀ (A : Tests.{u,v}) (D : Spectrum.{a,b} A.test) [PartialOrder D.Label]
    (P : Interpolation A D),
    (∀ s f, D.Supported s f →
      ∃ g, A.bounded (P.bound s) g ∧ D.transform g = D.transform f) ∧
    D.TypeComparison A.bounded ∧
    ∀ S : Spectrum.{c,d} A.test, SupportLink D S → S.TypeComparison A.bounded) ∧
  (∀ (B : Target.{u,v}) (S : Spectrum.{a,b} B.test) (R : Spectrum.{c,d} B.Stable)
    (q : R.Label → S.Label),
    (∀ x, {y | q y = x}.Finite) →
    (∀ f y, (∀ x, S.label x = q (R.label y) → S.transform f x = 0) →
      R.transform (B.ker.mkQ f) y = 0) →
    S.AllowsCuts → S.TypeComparison B.toTests.bounded → R.TypeComparison B.Image)

end Langlands.Endoscopy.Archimedean.CompactTransfer
