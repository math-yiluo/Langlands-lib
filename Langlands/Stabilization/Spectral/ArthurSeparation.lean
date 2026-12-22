import Langlands.Stabilization.Spectral.CountedSeparation
import Langlands.Stabilization.Spectral.OrdinarySeparation

/-! # The selected terms with the operator order of Arthur (3.1.1) -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w z

namespace ProperFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
  (R : ProperFamily D B κ) (h : ProperInputs.{w}) (S : Slice B)
  (s : Label F G D.hsmooth)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))

/-- Use the transported parabolic as base. In the ordinary case this applies the
integrated action, the standard map at zero and finally Weyl translation. -/
def arthurOp {f : AdelicGroupPoints F G → ℂ} (hf : Integrable f S.measure) (i : R.Pair) :=
  let P := R.terms h s L V
  let E := selectedSpan (s.parts L V (P.ρQ i) (P.norm_ρQ i))
  let U := testOperator S.measure (P.ρQ i) (P.norm_ρQ i) ((R.target h i).measurable S.measure) f hf
  let W := (P.intertwiningOp i).trans (P.transferOp i)
  summandCompression E (W.toContinuousLinearEquiv.toContinuousLinearMap ∘L U)

variable [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]

/-- Arthur's weights grouped by rational Levi orbit, with the selected operators
on the parabolics indexed by the regular elements. -/
def arthurSum {f : AdelicGroupPoints F G → ℂ} (hf : Integrable f S.measure) : ℂ :=
  ∑ i : R.Pair,
    ((LeviWeyl.orbitSize (R.P i.1) : ℂ) * (arthurWeight (R.P i.1) B.θ i.2.rep : ℂ)) *
      operatorTrace (R.arthurOp h S s L V hf i)

end ProperFamily

/-- The ordinary coefficient with the standard map followed by translation, on
selected spaces at the transported parabolics. -/
def ArthurSeparationStatement : Prop :=
  LeviHeightActionStatement → LeviWeylCountStatement → ∃ h : ProperInputs.{w},
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} (e : RealCharacterDual F G ≃L[ℝ] A)
    (C : ArchCartanFrame F G D.hsmooth) {κ : Type w}
    (R : ProperFamily D (ordinaryDatum D.hG e) κ)
    (_ : CountedDiscreteSpectrum D.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter D.hG))
    (_ : ∀ l, CountedDiscreteSpectrum D.hsmooth (R.source h l).ρ)
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (_ : IsRestrictedLevel (G := G) L) (V : Finset (Langlands.Global.FinitePlace F))
    (K : CompactOpenLevel (awayPoints F G V))
    (_ : K.subgroup.map (awayPoints F G V).subtype = CanonicalSelectedTrace.outside (G := G) L V)
    (pairs : Set (CanonicalInfinitesimalCharacter F G D.hsmooth ×
      (LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ)))
    {J : Type z} (f : J → AdelicGroupPoints F G → ℂ) (_ : ∀ t, IsRestrictedTensor D.hsmooth L V (f t)),
    let label := heckeLabel D.hsmooth V K
    let labels := label '' pairs
    ∀ s : labels,
    let B := ordinaryDatum D.hG e
    let S := ordinaryDatum.normOneSlice D.hG e
    let P := R.terms h s.val L V
    let radius := infinitesimalRadius F G D.hsmooth C
    ∃ (hf : ∀ t, Integrable (f t) Measure.haar) (hs : ∀ t, Integrable (f t) S.measure),
      (∀ t (b : ℝ),
        let term := fun i : {a // a ∈ pairs ∧ radius a.1 = b} =>
          coefficient (label i.val) L V B P (hf t) 0
        Summable (fun i => ‖term i‖) ∧ HasSum term (atRadius L V B P (hf t) labels radius b)) ∧
      ∀ j : labels,
        (∀ t i, IsTraceClass (R.arthurOp h S j.val L V (hs t) i) ∧
          operatorTrace (R.arthurOp h S j.val L V (hs t) i) =
            operatorTrace (R.fibreOp h S j.val L V (hs t) i)) ∧
        (∀ t, R.arthurSum h S j.val L V (hs t) = R.orbitSum h S j.val L V (hs t)) ∧
        DiscreteTermSeparation (fun t => coefficient j.val L V B P (hf t) 0)
          (fun t => R.arthurSum h S j.val L V (hs t))
          (fun t => integratedOperator S.measure (norm_canonicalL2RightAction D.hG)
            (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
            (f t) (hs t))
          (LinearIsometryEquiv.refl ℂ _) (levelSelectedParts D.hG D.hsmooth j.val.ν L V j.val.c)

end Langlands.Stabilization.Spectral
