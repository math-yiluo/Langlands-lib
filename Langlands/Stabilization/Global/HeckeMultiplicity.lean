import Langlands.Stabilization.Global.HeckePartition
import Langlands.Stabilization.Global.SupplementaryTraces
import Langlands.TraceFormula.Ordinary.IsotypicExpansion
import Langlands.TraceFormula.TwistedDiscrete.CanonicalTwistProof

/-! # Multiplicities in an ordinary Hecke fibre -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

universe r

namespace HeckeDiscrete
variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X)

/-- The canonical action of the full adelic group, with the identity twist. -/
def regular : Ordinary.TraceTerm.{0,0} (AdelicGroupPoints F X.G) where
  E := Lp ℂ 2 (canonicalMeasure F X.G)
  ρ := canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive
  isometry := norm_canonicalL2RightAction D.reductive
  continuous := continuous_canonicalL2RightAction_orbit D.reductive
  U := LinearIsometryEquiv.refl ℂ _
  commute _ _ := rfl

/-- A pointed copy inside the isotypic class. -/
abbrev copyOf (a : D.Parts) := (D.regular.model a).P

abbrev multSpace (a : D.Parts) := multiplicity D.regular.isometry (D.copyOf a)

def mult (a : D.Parts) : ℕ := Module.finrank ℂ (D.multSpace a)

/-- Integrate on the canonical quotient and compress to just one copy. -/
def copyOp (a : D.Parts) (f : X.D.space) :=
  summandCompression (D.copyOf a).space
    (canonicalIntegratedAction F X.G D.reductive f.val (D.test f))

def character (a : D.Parts) (f : X.D.space) : ℂ := operatorTrace (D.copyOp a f)

def partOp (a : D.Parts) (f : X.D.space) :=
  summandCompression a.val (canonicalIntegratedAction F X.G D.reductive f.val (D.test f))

def volume (X : HeckeStage F) [LocallyOfFiniteType X.G.X.hom] :
    HaarData (AdelicGroupPoints F X.G) where
  measurable := inferInstance
  borel := inferInstance
  vol := Measure.haar
  haar := inferInstance

/-- A realization of the chosen copy as a character on the symmetric Hecke space. -/
def Realizes (a : D.Parts) (σ : HeckeData.Symmetries F X.G)
    (π : TestAction.{0} (volume X) (X.D.symmetric σ)) : Prop :=
  IsTopologicallyIrreducible π.π ∧
  (∃ U : π.V ≃ₗᵢ[ℂ] (D.copyOf a).space,
    ∀ g x, (U (π.π g x)).val = D.regular.ρ g (U x).val) ∧
  ∀ f, operatorTrace (π.act f) = D.character a ⟨f.val, f.property.1⟩

end HeckeDiscrete

/-- Trace expansion with actual isotypic multiplicities, prior to any global
classification. Finiteness of the multiplicity space is used for positivity. -/
def HeckeMultiplicityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q),
    (∀ a : D.Parts, FiniteDimensional ℂ (D.multSpace a) → 0 < D.mult a) ∧
    (∀ f, IsTraceClass (D.operator q t c f) →
      (∀ a : D.parts q t c, IsTraceClass (D.partOp a.val f) ∧
        IsTraceClass (D.copyOp a.val f) ∧
        operatorTrace (D.partOp a.val f) = (D.mult a.val : ℂ) * D.character a.val f) ∧
      HasSum (fun a : D.parts q t c => (D.mult a.val : ℂ) * D.character a.val f)
        (operatorTrace (D.operator q t c f))) ∧
    ((∀ f, IsTraceClass (D.operator q t c f)) →
      ∀ (a : D.parts q t c) (σ : HeckeData.Symmetries F X.G), ∃ π, D.Realizes a.val σ π)

end Langlands.Stabilization.Global
