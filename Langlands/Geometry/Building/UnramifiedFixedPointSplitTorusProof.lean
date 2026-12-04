import Langlands.Geometry.Building.UnramifiedFixedPointSplitTorusStatement
import Langlands.Geometry.Building.UnramifiedSpecialReferenceApartment
import Langlands.Geometry.Building.UnramifiedSpecialApartmentChamberProof
import Langlands.Geometry.Building.UnramifiedStableChamberResidue
import Langlands.BruhatTits.IntegralModels.UnramifiedRecoveredSplitSource
import Langlands.BruhatTits.IntegralModels.UnramifiedFixedPairZeroModels
import Langlands.BruhatTits.IntegralModels.UnramifiedPairFacetSplitSource
import Langlands.Geometry.Building.TorusUnitFixationTransport

/-! # A maximal split torus whose unramified units fix the prescribed point -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj ValuativeRel Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

section ReferenceApartment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {iT : T.toGrp ⟶ G}
  [Mono ((GroupScheme.baseChange
    (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left]

private instance fixedPointTorusExtendedAffine :
    IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom
    (algebraBaseMap F (inertiaFixedField F)))
  infer_instance

local instance fixedPointSplitTorusIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
local instance fixedPointSplitTorusIntegerScalarTower : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
local instance fixedPointSplitTorusResidueAlgebra : Algebra 𝓀[F] (ResidueField (fixedFieldIntegers F)) :=
  (residueToFixedField F).toAlgebra
local instance fixedPointSplitTorusDiscreteValuationRing : IsDiscreteValuationRing (fixedFieldIntegers F) :=
  (separableUnramifiedArithmetic F).2.2.2.1
local instance fixedPointSplitTorusHenselianLocalRing : HenselianLocalRing (fixedFieldIntegers F) := fixedFieldIntegersIsHenselian F
local instance fixedPointSplitTorusResidueIsAlgebraic : Algebra.IsAlgebraic 𝓀[F] (ResidueField (fixedFieldIntegers F)) :=
  (fixedFieldResidueIsAlgClosure F).2
local instance fixedPointSplitTorusResidueFintype : Fintype 𝓀[F] := Fintype.ofFinite _
local instance fixedPointSplitTorusResidueIsAlgClosed : IsAlgClosed (ResidueField (fixedFieldIntegers F)) :=
  (fixedFieldResidueIsAlgClosure F).1

namespace KPApartmentData

variable (D : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT)
    (IntegerValuation.order (MaximalUnramified.valuation F)))

/-- The stable special chamber of `unramifiedSpecialApartmentChamber`, for the supplied
apartment datum. -/
private theorem exists_stableChamber_local
    (hG : IsConnectedReductive G)
    (hiT : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
    (C : CentralizerDatum
      (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
    (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) D C)
    (hD : GaloisStable F (inertiaFixedField F) iT D)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {iS : S.toGrp ⟶ G}
    (hiS : IsMaximalSplitTorus iS) (f : S ⟶ T)
    (hf : CommGroupScheme.groupHom f ≫ iT = iS) (hj : IsClosedSubgroup iT) :
    ∃ x : D.Apartment, AffineRootSystem.GalleryGeometry.IsRegular D.affineRoots x ∧
      ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
        galoisAffineAction F (inertiaFixedField F) iT D hD σ ''
            AffineRootSystem.facet D.affineRoots x =
          AffineRootSystem.facet D.affineRoots x := by
  have chamber := unramifiedSpecialApartmentChamber.{u}
  unfold UnramifiedSpecialApartmentChamberStatement at chamber
  set_option backward.isDefEq.respectTransparency true in
  with_reducible exact chamber F G hG S iS hiS T iT f hf hj hiT D C h6 hD

/-- The conclusion of `unramifiedStableChamberResidue` for the supplied data. -/
private theorem exists_stableChamberResidue_local
    (hGK : IsConnectedReductive (baseChanged F (inertiaFixedField F) G))
    (hiT : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
    (C : CentralizerDatum
      (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
    (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) D C)
    (hD : GaloisStable F (inertiaFixedField F) iT D)
    (hgeom : GeometricallyConnected G.X.hom) (x : D.Apartment)
    (hx : AffineRootSystem.GalleryGeometry.IsRegular D.affineRoots x)
    (hstable : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      galoisAffineAction F (inertiaFixedField F) iT D hD σ ''
          AffineRootSystem.facet D.affineRoots x =
        AffineRootSystem.facet D.affineRoots x) :
    ∃ (E : GaloisFacet F (inertiaFixedField F) iT D hD hGK hiT C h6)
      (N0 : RelativeComponentModelData ↥𝒪[F] F G)
      (_t : UnramifiedComponentModelRecovery N0
        ((unramifiedIntegerFacetModels
          (UnramifiedZeroDatum.ofConnectedReductive
            (baseChanged F (inertiaFixedField F) G) hGK)
          (integerBuildingData D hGK hiT C h6)).model E.val))
      (Q0 : SpecialFibreQuotientData N0),
      E.val.val = D.apartmentMap '' AffineRootSystem.facet D.affineRoots x ∧
      IsMaximalGaloisFacet F (inertiaFixedField F) iT D hD hGK hiT C h6 E ∧
      Q0.IsReductiveQuotient ∧
      ∀ (P : GroupScheme (Spec (CommRingCat.of 𝓀[F]))) (p : P ⟶ Q0.quotient),
        IsParabolicSubgroup p → IsIso p := by
  have residue := unramifiedStableChamberResidue F iT D hD hGK hiT C h6
  unfold UnramifiedStableChamberResidueStatement at residue
  set_option backward.isDefEq.respectTransparency true in
  with_reducible exact residue hgeom x hx hstable

/-- The conclusion of `exists_recoveredFixedBuildingPairZeroModels` for the supplied data. -/
private theorem exists_pairZeroModels_local
    (hG : IsConnectedReductive G)
    (hiT : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
    (C : CentralizerDatum
      (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
    (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) D C)
    (hD : GaloisStable F (inertiaFixedField F) iT D)
    (Z : UnramifiedZeroDatum F (baseChanged F (inertiaFixedField F) G))
    (p q : D.ReducedBuilding)
    (hp : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      galoisQuotientAction F (inertiaFixedField F) iT D hD σ p = p)
    (hq : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      galoisQuotientAction F (inertiaFixedField F) iT D hD σ q = q) :
    ∃ P : RecoveredBuildingFixerModels D {p, q},
      P.upper.neutral.integralPoints = Z.zeroPoints ⊓ D.pointwiseFixer {p, q} := by
  have pair := exists_recoveredFixedBuildingPairZeroModels D hG hiT C h6 hD Z p q hp hq
  unfold HasRecoveredFixedBuildingPairZeroModels at pair
  set_option backward.isDefEq.respectTransparency true in
  with_reducible exact pair

end KPApartmentData

/-- The split torus of `unramifiedPairFacetSplitSource`, transported to the generic fibre. -/
private theorem exists_maximalSplitTorus_of_pairFacetSplitSource
    (B : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) G))
    (Z : UnramifiedZeroDatum F (baseChanged F (inertiaFixedField F) G))
    (D₀ D₁ : RelativeComponentModelData ↥𝒪[F] F G)
    (E₀ E₁ : RelativeComponentModelData (fixedFieldIntegers F) (inertiaFixedField F)
      (baseChanged F (inertiaFixedField F) G))
    (p q : B.ReducedBuilding) (Fc : B.BuildingFacet)
    (r₀ : Nonempty (UnramifiedComponentModelRecovery D₀ E₀))
    (r₁ : Nonempty (UnramifiedComponentModelRecovery D₁ E₁))
    (hG : IsConnectedReductive G) (hp : p ∈ Fc.val)
    (hfull : E₀.full.integralPoints =
      characterValuationKernel (MaximalUnramified.valuation F)
        (baseChanged F (inertiaFixedField F) G) ⊓ B.pointwiseFixer {p, q})
    (hpair : E₀.neutral.integralPoints = Z.zeroPoints ⊓ B.pointwiseFixer {p, q})
    (hfacet : E₁.neutral.integralPoints = Z.zeroPoints ⊓ B.pointwiseFixer Fc.val)
    (Q : SpecialFibreQuotientData D₁) (hQ : Q.IsReductiveQuotient)
    (hpar : ∀ (P : GroupScheme (Spec (CommRingCat.of 𝓀[F]))) (i : P ⟶ Q.quotient),
      IsParabolicSubgroup i → IsIso i)
    (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (hS : IsSplitTorus S.toGrp)
    (a : ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S).toGrp ⟶ G)
    (ha : IsMaximalSplitTorus a)
    (s : ((CommGroupScheme.baseChange
      (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S).toGrp ⟶ Q.quotient)
    (hs : IsMaximalSplitTorus s) :
    ∃ (S' : CommGroupScheme (Spec (CommRingCat.of F))) (iS' : S'.toGrp ⟶ G),
      IsMaximalSplitTorus iS' ∧ IsFixedByUnramifiedTorusUnits F iS' q := by
  have lift := unramifiedPairFacetSplitSource B Z D₀ D₁ E₀ E₁ p q Fc
  unfold UnramifiedPairFacetSplitSourceStatement at lift
  set_option backward.isDefEq.respectTransparency true in
  with_reducible
    have hlift := lift r₀ r₁ hG hp hfull hpair hfacet Q hQ hpar S hS a ha s hs
    obtain ⟨_, j, _, _, _, hjgen, hjfix⟩ := hlift
    exact ⟨_, D₀.neutral.genericTorusMap S j, hjgen, hjfix⟩

namespace KPApartmentData

variable (D : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT)
    (IntegerValuation.order (MaximalUnramified.valuation F)))

/-- In a genuine special reference apartment, use its stable ordinary facet
as the source of the split torus lifted into the prescribed-point pair model. -/
theorem exists_maximalSplitTorus_fixing_of_specialApartment
    (hG : IsConnectedReductive G)
    (hiT : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
    (C : CentralizerDatum
      (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
    (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) D C)
    (hD : GaloisStable F (inertiaFixedField F) iT D)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {iS : S.toGrp ⟶ G}
    (hiS : IsMaximalSplitTorus iS) (f : S ⟶ T)
    (hf : CommGroupScheme.groupHom f ≫ iT = iS) (hj : IsClosedSubgroup iT)
    (q : D.ReducedBuilding)
    (hq : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      galoisQuotientAction F (inertiaFixedField F) iT D hD σ q = q) :
    ∃ (S' : CommGroupScheme (Spec (CommRingCat.of F))) (iS' : S'.toGrp ⟶ G),
      IsMaximalSplitTorus iS' ∧ IsFixedByUnramifiedTorusUnits F iS' q := by
  have hGK : IsConnectedReductive (baseChanged F (inertiaFixedField F) G) :=
    hG.baseChange_of_algebraicExtension (K := inertiaFixedField F)
  let Z := UnramifiedZeroDatum.ofConnectedReductive
    (baseChanged F (inertiaFixedField F) G) hGK
  let B := integerBuildingData D hGK hiT C h6
  let M := unramifiedIntegerFacetModels Z B
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  have hgeom : GeometricallyConnected G.X.hom := G.geometricallyConnected_of_connected
  obtain ⟨x, hx, hstable⟩ := exists_stableChamber_local D hG hiT C h6 hD hiS f hf hj
  obtain ⟨Fc, N0, t, Q0, hFc, -, hQ0, hpar⟩ :=
    exists_stableChamberResidue_local D hGK hiT C h6 hD hgeom x hx hstable
  let R : RecoveredApartmentFixerModels D (AffineRootSystem.facet D.affineRoots x) :=
    { lower := N0
      upper := M.model Fc.val
      recovery := t
      full_integralPoints :=
        (unramifiedIntegerFacetModels_full_integralPoints Z B Fc.val).trans
          (congrArg (fun Ω => characterValuationKernel (MaximalUnramified.valuation F)
            (baseChanged F (inertiaFixedField F) G) ⊓ D.pointwiseFixer Ω) hFc) }
  obtain ⟨A, hA, a, ha, s, hs⟩ :=
    RecoveredApartmentFixerModels.exists_integralSplitSource hG C h6 hiS hf R Q0 hQ0
  obtain ⟨p, hpFc, hpfix⟩ := Fc.property
  obtain ⟨P, hPneutral⟩ := exists_pairZeroModels_local D hG hiT C h6 hD Z p q hpfix hq
  exact exists_maximalSplitTorus_of_pairFacetSplitSource B Z P.lower N0 P.upper
    (M.model Fc.val) p q Fc.val ⟨P.recovery⟩ ⟨t⟩ hG hpFc P.full_integralPoints hPneutral
    (unramifiedIntegerFacetModels_neutral_integralPoints Z B Fc.val) Q0 hQ0 hpar A hA a ha s hs

end KPApartmentData
end ReferenceApartment

/-- Unit fixation transported along an equivariant map. The two actions are found by
unification with the equivariance hypothesis. -/
private theorem isFixedByUnramifiedTorusUnits_of_equivariant
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A G : GroupScheme (Spec (CommRingCat.of F))} {i : A ⟶ G} {Y Z : Type*}
    {_ : MulAction (rationalPoints (baseChanged F (inertiaFixedField F) G)) Y}
    {_ : MulAction (rationalPoints (baseChanged F (inertiaFixedField F) G)) Z}
    {q : Y} (hq : IsFixedByUnramifiedTorusUnits F i q) (r : Y → Z)
    (hr : ∀ (g : rationalPoints (baseChanged F (inertiaFixedField F) G)) (z : Y),
      r (g • z) = g • r z)
    {y : Z} (hry : r q = y) : IsFixedByUnramifiedTorusUnits F i y := by
  subst hry
  exact IsFixedByScalarTorusUnits.map hq r hr

/-- The exact published fixed-point split-torus statement, with no added
hypotheses, in arbitrary universe and both characteristics. -/
theorem unramifiedFixedPointSplitTorus : UnramifiedFixedPointSplitTorusStatement.{u} := by
  intro F _ _ _ _ G hG T iT
  let : IsAffineHom G.X.hom := hG.isAffineHom
  intro hiT
  have := mono_of_isMaximalSplitTorus hiT
  have : Mono ((GroupScheme.baseChange
      (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left :=
    mono_of_isMaximalSplitTorus hiT
  intro D C h6 hD y hy
  have reference := unramifiedSpecialReferenceApartment.{u}
  unfold UnramifiedSpecialReferenceApartmentStatement at reference
  set_option backward.isDefEq.respectTransparency true in
  with_reducible
    have he := reference F G hG T iT hiT D C h6 hD y hy
    obtain ⟨S, iS, hiS, hreal⟩ := he
  unfold SpecialReferenceRealization at hreal
  obtain ⟨T', j, f, hf, hj, hi', E, C', h6', hE, q, r, hqfix, hry, hr⟩ := hreal
  let := mono_of_isMaximalSplitTorus hi'
  have : Mono ((GroupScheme.baseChange
      (algebraBaseMap F (inertiaFixedField F))).map j).hom.hom.left :=
    mono_of_isMaximalSplitTorus hi'
  have ofApartment := KPApartmentData.exists_maximalSplitTorus_fixing_of_specialApartment E hG
  set_option backward.isDefEq.respectTransparency true in
  with_reducible
    have htorus := ofApartment hi' C' h6' hE hiS f hf hj q hqfix
    obtain ⟨S', iS', hiS', hfix⟩ := htorus
  refine ⟨S', iS', hiS', ?_⟩
  set_option backward.isDefEq.respectTransparency true in
  with_reducible exact isFixedByUnramifiedTorusUnits_of_equivariant hfix r hr hry

end Langlands.Geometry.Building
