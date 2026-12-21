import Langlands.Stabilization.Global.HeckeJoint

/-! # Ordinary discrete traces in a joint spectral fibre -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global

universe u

namespace HeckeJoint

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {S : Finset (FinitePlace F)} (J : HeckeJoint X S) (hG : IsConnectedReductive X.G)

/-- Isotypic classes with the indicated infinitesimal and spherical characters. -/
abbrev ordinaryParts (a : J.pairs) :=
  levelSelectedParts hG J.twist.smooth (J.label a).ν X.U.K S (J.label a).c

variable (f : X.Level S) (hf : Integrable f.val (Measure.haar : Measure (AdelicGroupPoints F X.G)))

/-- Compression of the full Haar integral of the canonical right action. -/
def ordinaryOp (a : J.pairs) :=
  summandCompression (space (J.ordinaryParts hG a)) (canonicalIntegratedAction F X.G hG f.val hf)

/-- The sum of traces on the outside fixed vectors of the selected classes. -/
def ordinaryTerm (a : J.pairs) : ℂ :=
  CanonicalSelectedTrace.term hG (LinearIsometryEquiv.refl ℂ _) (J.ordinaryParts hG a)
    (CanonicalSelectedTrace.outside (G := X.G) X.U.K S) f.val hf

end HeckeJoint

/-- On an ordinary group with trivial split component the normalized main trace
is the canonical compression trace. A translate estimate gives the expansion
on outside fixed vectors, also after summing over a set of pairs. -/
def HeckeOrdinaryStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (S : Finset (FinitePlace F)) (J : HeckeJoint X S)
    {hG : IsConnectedReductive X.G} {A : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [Subsingleton A] (B : Datum hG A),
    (volume : Measure A) Set.univ = 1 →
    X.D.X = ⊥ → X.D.θ = .refl _ → J.twist.omega = 1 →
    B.θ = .refl _ → B.ω = 1 → B.a = 1 → B.ξ = 1 → B.θa = 1 →
    B.U = LinearIsometryEquiv.refl ℂ _ →
    ∀ (f : X.Level S) (hf : Integrable f.val (Measure.haar : Measure (AdelicGroupPoints F X.G))),
    let main := fun a : J.pairs => ∫ p, operatorTrace (mainOp (J.label a) X.U.K S B hf p)
    let tr := fun a : J.pairs => operatorTrace (J.ordinaryOp hG f hf a)
    let estimate := fun a : J.pairs =>
      HasTranslateEstimate (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} hG)
        (Measure.haar : Measure (AdelicGroupPoints F X.G)) (space (J.ordinaryParts hG a)) f.val
    (∀ a, main a = tr a) ∧
    (∀ a, estimate a →
      IsTraceClass (J.ordinaryOp hG f hf a) ∧
      J.ordinaryTerm hG f hf a = tr a ∧
      HasSum (fun E : J.ordinaryParts hG a =>
        fixedTrace (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} hG)
          (norm_canonicalL2RightAction hG) E.val.val (CanonicalSelectedTrace.outside (G := X.G) X.U.K S)
          (canonicalIntegratedAction F X.G hG f.val hf)) (tr a)) ∧
    ∀ T : Set J.pairs, Summable (fun a : T => ‖main a.val‖) →
      HasSum (fun a : T => tr a.val) (∑' a : T, main a.val) ∧
      ((∀ a ∈ T, estimate a) →
        HasSum (fun a : T => J.ordinaryTerm hG f hf a.val) (∑' a : T, main a.val))

end Langlands.Stabilization.Global
