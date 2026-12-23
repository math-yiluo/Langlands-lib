import Langlands.Stabilization.Local.Weighted.GermsStatement
import Langlands.Stabilization.Local.Weighted.WeightedGerm

/-! # Local representatives of the geometric defect, MW VIII.4.4 -/

noncomputable section
open Classical Filter

namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Weighted

universe u v w z r

/-- The compact test classes vanishing locally at all exceptional semisimple
classes. The exceptional set is empty outside the special triples. -/
def tests00 (B : Tests.{u,v}) {Z : Type z} [TopologicalSpace Z] (q : B.Index → Z)
    (X : Set Z) : Submodule ℂ B.Q :=
  ⨅ z ∈ X, vanishing B (regularNear B q {z})

/-- Proper Levi terms, split into the bottom term and the strictly intermediate
terms, for the two weighted expansions at the class `y`. -/
structure GermData (A B : Tests.{u,v}) {Y : Type w} [TopologicalSpace Y] (p : A.Index → Y)
    (y : Y) (E : Set Y) {Z : Type z} [TopologicalSpace Z] (q : B.Index → Z) (X : Set Z)
    (I IE : Dist A →ₗ[ℂ] Dist B) where
  ambient : Z
  L : Type r
  [finite : Fintype L]
  T : L → Tests.{u,v}
  J : ∀ l, Dist (T l) →ₗ[ℂ] Dist B
  JE : ∀ l, Dist (T l) →ₗ[ℂ] Dist B
  h : ∀ l, Dist A →ₗ[ℂ] Dist (T l)
  hE : ∀ l, Dist A →ₗ[ℂ] Dist (T l)
  g : Dist A →ₗ[ℂ] Dist B
  gE : Dist A →ₗ[ℂ] Dist B
  ordinary : WeightedExpansion A B (equisingularNear A p {y} E) q {ambient} I
    (I.comp (shalikaProjection A p {y}) + properLeviTerms A B T J h) g
  endoscopic : WeightedExpansion A B (equisingularNear A p {y} E) q {ambient} IE
    (IE.comp (shalikaProjection A p {y}) + properLeviTerms A B T JE hE) gE
  lowerGerms : ∀ l, ∀ᶠ γ in equisingularNear A p {y} E, hE l γ = h l γ
  lowerIntegrals : ∀ l, ∀ τ ∈ LinearMap.range (h l), JE l τ = J l τ
  comparison : ambient ∉ X → ∀ᶠ γ in equisingularNear A p {y} E, gE γ = g γ

attribute [instance] GermData.finite

/-- Cutoff on the exceptional classes expressed dually. -/
def ExceptionalStatement : Prop :=
  ∀ (B : Tests.{u,v}) {Z : Type z} [TopologicalSpace Z] (q : B.Index → Z),
    tests00 B q ∅ = ⊤ ∧ ∀ (X : Set Z) (f : B.Q), f ∈ tests00 B q X ↔
      ∀ z ∈ X, ∀ τ ∈ supportedOn B q {z}, τ f = 0

/-- Linear interpolation on the dual of a finite-dimensional local quotient. -/
def InterpolationStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (F : Filter A.Index) [FiniteDimensional ℂ (LocalTests A F)]
    (D : Dist A →ₗ[ℂ] Dist B), ∃ φ : B.Q →ₗ[ℂ] A.Q,
      ∀ f, ∀ τ ∈ geometricAt A F, τ (φ f) = D τ f

/-- Equations (2) and (3), and extension from general position to the class.
The functional `R` is evaluation on an almost compact class with the ordinary
Shalika property near `y`. -/
def LocalDefectStatement : Prop :=
  ∀ (A B : Tests.{u,v}) {Y : Type w} [TopologicalSpace Y] (p : A.Index → Y) (y : Y) (E : Set Y)
    {Z : Type z} [TopologicalSpace Z] (q : B.Index → Z) (X : Set Z)
    (I IE : Dist A →ₗ[ℂ] Dist B) [FiniteDimensional ℂ (LocalTests A (regularNear A p {y}))],
    GermData.{u,v,w,z,r} A B p y E q X I IE →
    let D := IE - I
    let g := shalikaProjection A p {y}
    ∃ φ : B.Q →ₗ[ℂ] A.Q, ∀ f ∈ tests00 B q X,
      (∀ᶠ γ in equisingularNear A p {y} E, D γ f = D (g γ) f ∧ D γ f = γ (φ f)) ∧
      ∀ (V : Set A.Index), Detects A (regularNear A p {y}) V →
        regularSpan A V ≤ supportedOn A p E →
        ∀ R : Module.Dual ℂ (Dist A), (∀ᶠ γ in nearClasses A p {y}, R (g γ) = R γ) →
        (∀ γ ∈ regularSpan A V, D γ f = R γ) → ∀ τ ∈ supportedOn A p {y}, D τ f = R τ

def EpsilonGermStatement : Prop :=
  InterpolationStatement.{u,v} ∧
  (OrdinaryShalikaLaws.{u,v,z} → ExceptionalStatement.{u,v,z}) ∧
  (OrdinaryShalikaLaws.{u,v,w} → OrdinaryShalikaLaws.{u,v,z} → LocalDefectStatement.{u,v,w,z,r})

end Langlands.Stabilization.Local.Epsilon
