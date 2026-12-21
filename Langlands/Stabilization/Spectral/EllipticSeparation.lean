import Langlands.Stabilization.Spectral.ProperSliceSeparation
import Langlands.Stabilization.Spectral.FixedRadius
import Langlands.TraceFormula.TwistedDiscrete.EllipticRows

/-! # The selected trace and the radius sum from counted elliptic eigenvectors -/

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

namespace Langlands.Stabilization.Spectral

universe u w z

/-- At every compact open finite level, require the counted bases for the main
and induced representations. The level may impose conditions at the displayed places. -/
def HasEllipticSelection {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w})
    (labels : Set (Label F G D.hsmooth)) (s : labels)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace F)) : Prop :=
  let P := R.terms h s.val L V
  ∀ C : OpenSubgroup (FiniteAdelicGroupPoints F G),
    IsCompact (C : Set (FiniteAdelicGroupPoints F G)) →
    let K := C.toSubgroup.map (ofFinite F G).toMonoidHom
    Nonempty (EllipticRows.{u,0,0,0} D.hsmooth B B.action (fun j : labels => mainSpace j.val L V B) K) ∧
      ∀ l, Nonempty (EllipticRows.{u,0,0,0} D.hsmooth B (P.ρP l)
        (fun j : labels => selectedSpan ((selected j.val L V B P).selected l)) K)

/-- For labels indexed by Hecke characters, counted elliptic rows give absolute
summation at fixed radius and the canonical separation with the proper sum. -/
def EllipticSeparationStatement : Prop :=
  SliceInputs.{u,w,z} → ProperSliceSeparationStatement.{u,w,z} → FixedRadiusStatement.{u,0,w} →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w}) (S : Slice B)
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
    let P := R.terms h s.val L V
    let r := canonicalLabel B.ξ B.continuous_ξ s.val
    (B.ξ = 1 → r = s.val) ∧ R.Realizes h P.transferOp ∧
    R.Standard (fun i => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)) ∧
    ∃ (hf : ∀ t, Integrable (f t) Measure.haar)
      (hs : ∀ t, Integrable (fun g => B.splitTest (f t) (g, 0)) S.measure),
      (∀ t, IntegrableTraces s.val L V B P (hf t)) ∧
      (∀ t (radius : CanonicalInfinitesimalCharacter F G D.hsmooth → ℝ) (b : ℝ),
        let term := fun i : {a // a ∈ pairs ∧ radius a.1 = b} =>
          coefficient (label i.val) L V B P (hf t) 0
        Summable (fun i => ‖term i‖) ∧ HasSum term (atRadius L V B P (hf t) labels radius b)) ∧
      ∀ T W, R.Realizes h T → R.Standard W →
        DiscreteTermSeparation (fun t => coefficient s.val L V B P (hf t) 0)
          (fun t => ∫ p, R.mwSum h s.val L V (hf t) p T W)
          (fun t => integratedOperator S.measure (norm_canonicalL2RightAction D.hG)
            (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
            (SelectedFourier.shift B.ξ 1 (fun g => B.splitTest (f t) (g, 0)))
            (SelectedFourier.integrable_shift 1
              (continuous_subtype_val.comp B.continuous_ξ).aestronglyMeasurable (hs t)))
          B.U (levelSelectedParts D.hG D.hsmooth r.ν L V r.c)

end Langlands.Stabilization.Spectral
