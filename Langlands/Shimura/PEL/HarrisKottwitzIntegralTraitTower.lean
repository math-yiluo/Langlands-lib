import Langlands.Shimura.PEL.HarrisKottwitzIntegralDivisionProper
import Langlands.Shimura.PEL.HarrisKottwitzProductRepresentation

/-! # The integral Harris towers over a place trait -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.GaloisRepresentation
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime]
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
variable {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}

set_option hygiene false in
local notation "moduli" =>
  ObjectProperty.ι (D.rationalInvolution.PrimeToLevelSufficientlySmall p) ⋙
    (WithAwayLevel.classTowerPresheaf Dat P hAway compatibility).flip

variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)

/-- The selected integral representation at a sufficiently small tame level. -/
def cmIntegralRepresentation (U : SmallTameLevel D p) :
    IntegralRepresentation Dat P hAway compatibility U.obj :=
  Classical.choice (hRep U.obj U.property).1

/-- The integral scheme tower using the transporter maps induced on representations. -/
def cmIntegralBaseTower : SmallTameLevel D p ⥤ PrimeLocalBases F p where
  obj U := (cmIntegralRepresentation hRep U).scheme
  map {U V} f := (cmIntegralRepresentation hRep U).levelMap f.hom (cmIntegralRepresentation hRep V)
  map_id U := by
    apply (ULiftYoneda.fullyFaithful.{1} (PrimeLocalBases F p)).map_injective
    simp [IntegralRepresentation.uliftYoneda_map_levelMap]
  map_comp f g := by
    apply (ULiftYoneda.fullyFaithful.{1} (PrimeLocalBases F p)).map_injective
    simp [IntegralRepresentation.uliftYoneda_map_levelMap, Category.assoc]

/-- Representation of the integral moduli presheaf is natural in tame level. -/
def cmIntegralBaseTower_represents : cmIntegralBaseTower hRep ⋙ uliftYoneda.{1} ≅ moduli :=
  NatIso.ofComponents (fun U => (cmIntegralRepresentation hRep U).represents) (by
    intro U V f
    simp [cmIntegralBaseTower, IntegralRepresentation.uliftYoneda_map_levelMap, Category.assoc])

omit [IsCMField F] in
/-- The selected integral scheme is smooth over the prime-local base. -/
theorem cmIntegralBaseTower_smooth (U : SmallTameLevel D p) :
    Smooth ((cmIntegralBaseTower hRep).obj U).obj.hom :=
  ((hRep U.obj U.property).2 (cmIntegralRepresentation hRep U)).1

variable (v : Global.FinitePlace F) [v.asIdeal.LiesOver (rationalPrimePlace p).asIdeal]

/-- The actual integral Harris scheme tower over the place trait in the normalized
rational Harris base convention. -/
def cmIntegralTraitTower : SmallTameLevel D p ⥤ Over (Spec (.of (CMIntegralTraitRing v))) :=
  cmIntegralBaseTower hRep ⋙ ObjectProperty.ι _ ⋙ cmConjugateTraitBaseChange (E := E) p v

omit [IsCMField F] in
/-- The models over the place trait are smooth. -/
theorem cmIntegralTraitTower_smooth (U : SmallTameLevel D p) :
    Smooth ((cmIntegralTraitTower hRep v).obj U).hom :=
  MorphismProperty.pullback_snd (P := @Smooth) _ _ (cmIntegralBaseTower_smooth hRep U)

omit [IsCMField F] in
/-- The same models are proper in the division case. -/
theorem cmIntegralTraitTower_proper
    (hProper : IntegralDivisionProperStatement Dat P hAway compatibility) (hdiv : D.IsDivision)
    (U : SmallTameLevel D p) : IsProper ((cmIntegralTraitTower hRep v).obj U).hom :=
  MorphismProperty.pullback_snd (P := @IsProper) _ _
    (hProper hdiv U.obj U.property (cmIntegralRepresentation hRep U))

omit [IsCMField F] in
/-- Finite étaleness of the integral level maps survives passage to the place trait. -/
theorem cmIntegralTraitTower_finiteEtale
    (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
    {U V : SmallTameLevel D p} (f : U ⟶ V) :
    IsFinite ((cmIntegralTraitTower hRep v).map f).left ∧
      Etale ((cmIntegralTraitTower hRep v).map f).left := by
  let X := ((cmIntegralBaseTower hRep).obj U).obj
  let Y := ((cmIntegralBaseTower hRep).obj V).obj
  let a := ((cmIntegralBaseTower hRep).map f).hom
  let b := cmConjugateTraitPoint (E := E) p v
  have hpb : IsPullback ((Over.pullback b).map a).left (pullback.fst X.hom b)
      (pullback.fst Y.hom b) a.left := by
    have hs : ((Over.pullback b).map a).left ≫ pullback.snd Y.hom b =
        pullback.snd X.hom b := Over.w ((Over.pullback b).map a)
    have hf : ((Over.pullback b).map a).left ≫ pullback.fst Y.hom b =
        pullback.fst X.hom b ≫ a.left := pullback.lift_fst _ _ _
    refine IsPullback.of_right ?_ hf (IsPullback.of_hasPullback Y.hom b).flip
    rw [hs, Over.w a]
    exact (IsPullback.of_hasPullback X.hom b).flip
  obtain ⟨hf, he⟩ := hEtale f.hom U.property V.property
    (cmIntegralRepresentation hRep U) (cmIntegralRepresentation hRep V)
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) hpb.flip hf,
    MorphismProperty.of_isPullback (P := @Etale) hpb.flip he⟩

variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)

set_option hygiene false in
local notation "chosen" => chosenCMLevelRepresentation D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
set_option hygiene false in
local notation "rationalTower" => Kp.smallProductLevelFunctor ⋙ representedCMOverTower D C
  P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  P.square P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale chosen

/-- The actual models over the place trait have the rational hyperspecial product
tower as their generic fibre, compatibly with all tame transporter maps. -/
def cmIntegralTraitGenericTowerComparison :
    cmIntegralTraitTower hRep v ⋙ Over.pullback (cmIntegralTraitGenericMap v) ≅ rationalTower :=
  let original := cmIntegralBaseTower hRep ⋙ ObjectProperty.ι _
  let comp := cmPrimeLocalConjugateTowerComparison D C P p Kp dualityNaturality compatibility hAway
    existence geometry (cmIntegralBaseTower hRep) (cmIntegralBaseTower_smooth hRep)
    (cmIntegralBaseTower_represents hRep) hGen q
  Functor.associator original (cmConjugateTraitBaseChange (E := E) p v)
      (Over.pullback (cmIntegralTraitGenericMap v)) ≪≫
    Functor.isoWhiskerLeft original (cmConjugateTraitGenericIso (E := E) p v) ≪≫
    Functor.isoWhiskerRight comp (ObjectProperty.ι _)

set_option hygiene false in
local notation "compare" => cmIntegralTraitGenericTowerComparison hRep v Kp dualityNaturality
  existence geometry hGen q

/-- Inclusion of the rational Harris scheme as the generic fibre of the model. -/
def cmIntegralTraitGenericInclusion (U : SmallTameLevel D p) :
    ((rationalTower).obj U).left ⟶ ((cmIntegralTraitTower hRep v).obj U).left :=
  ((compare).inv.app U).left ≫
    pullback.fst ((cmIntegralTraitTower hRep v).obj U).hom (cmIntegralTraitGenericMap v)

/-- The square exhibiting the rational Harris scheme as the generic fibre. -/
theorem cmIntegralTraitGenericInclusion_isPullback (U : SmallTameLevel D p) :
    IsPullback (cmIntegralTraitGenericInclusion hRep v Kp dualityNaturality existence geometry hGen q U)
      ((rationalTower).obj U).hom ((cmIntegralTraitTower hRep v).obj U).hom (cmIntegralTraitGenericMap v) := by
  let b := ((cmIntegralTraitTower hRep v).obj U).hom
  let e := (Over.forget (Spec (.of F))).mapIso ((compare).app U)
  refine (IsPullback.of_hasPullback b (cmIntegralTraitGenericMap v)).of_iso' e.symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    rfl
  · rw [Iso.refl_hom, Category.comp_id]
    exact Over.w ((compare).inv.app U)
  · simp [b]
  · simp

/-- Generic-fibre inclusion commutes with the transporter maps. -/
@[reassoc]
theorem cmIntegralTraitGenericInclusion_naturality {U V : SmallTameLevel D p} (f : U ⟶ V) :
    cmIntegralTraitGenericInclusion hRep v Kp dualityNaturality existence geometry hGen q U ≫
        ((cmIntegralTraitTower hRep v).map f).left =
      ((rationalTower).map f).left ≫
        cmIntegralTraitGenericInclusion hRep v Kp dualityNaturality existence geometry hGen q V := by
  have hf := congrArg (fun t => t.left) ((compare).inv.naturality f)
  change ((rationalTower).map f).left ≫ ((compare).inv.app V).left =
    ((compare).inv.app U).left ≫
      ((Over.pullback (cmIntegralTraitGenericMap v)).map ((cmIntegralTraitTower hRep v).map f)).left at hf
  have hfst : ((Over.pullback (cmIntegralTraitGenericMap v)).map
      ((cmIntegralTraitTower hRep v).map f)).left ≫
          pullback.fst ((cmIntegralTraitTower hRep v).obj V).hom (cmIntegralTraitGenericMap v) =
        pullback.fst ((cmIntegralTraitTower hRep v).obj U).hom (cmIntegralTraitGenericMap v) ≫
          ((cmIntegralTraitTower hRep v).map f).left := pullback.lift_fst _ _ _
  simpa only [cmIntegralTraitGenericInclusion, Category.assoc, hfst] using
    (congrArg (· ≫ pullback.fst ((cmIntegralTraitTower hRep v).obj V).hom
      (cmIntegralTraitGenericMap v)) hf).symm

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
