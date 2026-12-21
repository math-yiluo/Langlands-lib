import Langlands.Stabilization.Global.HeckeOrdinary

/-! # The global discrete trace of a transferred Hecke class -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe r

/-- Ordinary joint spectral data at all admissible levels on the same group. -/
structure HeckeDiscrete {F : Type} [Field F] [NumberField F]
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] where
  reductive : IsConnectedReductive X.G
  central : X.D.X = ⊥
  ordinary : X.D.θ = .refl _
  level : ∀ S : Finset (FinitePlace F), X.V ⊆ S → HeckeJoint X S
  omega : ∀ S h, (level S h).twist.omega = 1
  test : ∀ f : X.D.space, Integrable f.val (Measure.haar : Measure (AdelicGroupPoints F X.G))

namespace HeckeDiscrete
variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X) {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)

/-- Isotypic classes selected at some admissible level for the given radius
and image of the Hecke class. -/
def parts : Set (isotypicParts (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive)
    (norm_canonicalL2RightAction D.reductive)) :=
  {E | ∃ S, ∃ h : X.V ⊆ S, ∃ a : (D.level S h).fibre (q ∘ classOf) t c,
    E ∈ (D.level S h).ordinaryParts D.reductive a.val}

/-- The selected parts at a given level are disjoint, and account for all
global parts in the fibre having nonzero outside fixed vectors there. -/
def Covers : Prop :=
  ∀ S (h : X.V ⊆ S),
    let J := D.level S h
    let T := J.fibre (q ∘ classOf) t c
    (∀ (a b : T), a ≠ b →
      Disjoint (J.ordinaryParts D.reductive a.val) (J.ordinaryParts D.reductive b.val)) ∧
    ∀ E : D.parts q t c,
      fixedIn (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive)
        E.val.val (CanonicalSelectedTrace.outside (G := X.G) X.U.K S : Set (AdelicGroupPoints F X.G)) ≠ ⊥ →
      ∃ a : T, E.val ∈ J.ordinaryParts D.reductive a.val

/-- The genuine discrete operator on the closed span of the global isotypic classes. -/
def operator (f : X.D.space) :=
  summandCompression (space (D.parts q t c))
    (canonicalIntegratedAction F X.G D.reductive f.val (D.test f))

/-- The linear form is the trace of the actual discrete operator on every test. -/
def IsTrace (R : X.D.space →ₗ[ℂ] ℂ) : Prop :=
  ∀ f, IsTraceClass (D.operator q t c f) ∧ R f = operatorTrace (D.operator q t c f)

/-- The same linear form recovered from a whole joint fibre at each admissible level. -/
def AtLevels (R : X.D.space →ₗ[ℂ] ℂ) : Prop :=
  ∀ S (h : X.V ⊆ S) (f : X.Level S),
    let J := D.level S h
    let T := J.fibre (q ∘ classOf) t c
    let hf := D.test (includeLevel f)
    (∀ a : T, IsTraceClass (J.ordinaryOp D.reductive f hf a.val) ∧
      J.ordinaryTerm D.reductive f hf a.val = operatorTrace (J.ordinaryOp D.reductive f hf a.val)) ∧
    HasSum (fun a : T => operatorTrace (J.ordinaryOp D.reductive f hf a.val)) (R (includeLevel f)) ∧
    HasSum (fun a : T => J.ordinaryTerm D.reductive f hf a.val) (R (includeLevel f))

end HeckeDiscrete

/-- The trace on the global discrete space is a linear form uniquely determined
by its joint spectral sums on the admissible levels. -/
def HeckeDiscreteStatement : Prop :=
  HeckeLevelsStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X) {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q),
    D.Covers q t c → (∀ f, IsTraceClass (D.operator q t c f)) →
      (∃! R, D.IsTrace q t c R) ∧
      ∀ R, D.IsTrace q t c R ↔ D.AtLevels q t c R

end Langlands.Stabilization.Global
