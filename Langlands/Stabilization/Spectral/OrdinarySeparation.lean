import Langlands.Stabilization.Spectral.ProperFibre
import Langlands.TraceFormula.Ordinary.NormalizedHaar
import Langlands.TraceFormula.Ordinary.Radius

/-! # Separation and the radius sum on the norm-one subgroup -/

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

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w z

/-- The identity twist, with the norm-one measure determined by the chosen
height coordinates. The operator on the main space is the ordinary right action
integrated against the unshifted test. -/
def OrdinarySeparationStatement : Prop :=
  SliceInputs.{u,w,z} → ProperSliceSeparationStatement.{u,w,z} → FixedRadiusStatement.{u,0,w} →
  EllipticSeparationStatement.{u,w,z} → ProperFibreStatement.{u,w,z} → LeviWeylCountStatement →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} (e : RealCharacterDual F G ≃L[ℝ] A)
    (C : ArchCartanFrame F G D.hsmooth) {κ : Type w}
    (R : ProperFamily D (ordinaryDatum D.hG e) κ) (h : ProperInputs.{w})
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
    ∀ s : labels, HasEllipticSelection R h labels s L V →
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
        (∀ t i, IsTraceClass (R.fibreOp h S j.val L V (hs t) i)) ∧
        DiscreteTermSeparation (fun t => coefficient j.val L V B P (hf t) 0)
          (fun t => R.orbitSum h S j.val L V (hs t))
          (fun t => integratedOperator S.measure (norm_canonicalL2RightAction D.hG)
            (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
            (f t) (hs t))
          (LinearIsometryEquiv.refl ℂ _) (levelSelectedParts D.hG D.hsmooth j.val.ν L V j.val.c)

end Langlands.Stabilization.Spectral
