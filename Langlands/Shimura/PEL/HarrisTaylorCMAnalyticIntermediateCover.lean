import Langlands.Geometry.Analytic.StrongEtaleSmallIndexComparisonProof
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticNormalCover
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelRigidityProof

/-! # A common analytic Galois cover for a CM level inclusion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry
open Langlands.Analytic.SchemeAnalytification
open Langlands.Analytic.SaturatedAtlasPresentation

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra F K]

local notation "anTower" => cmFieldAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q K
local notation "rigid" => cmSmallLevelRigidity D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "cover" => cmFieldAnalyticNormalGaloisCover D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q K

section ResidualSubgroup

variable (U V W : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(W.obj.subgroup.subgroupOf V.obj.subgroup).Normal]
  [(W.obj.subgroup.subgroupOf U.obj.subgroup).Normal]

/-- Include the residual quotient `V/W` into the full deck group `U/W`. -/
def smallCMResidualSubgroupMap : SmallCMResidualGroup D V W →* SmallCMResidualGroup D U W :=
  QuotientGroup.quotientMapSubgroupOfOfLe (le_refl W.obj.subgroup) hVU

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp]
theorem smallCMResidualSubgroupMap_mk (g : V.obj.subgroup) :
    smallCMResidualSubgroupMap D U V W hVU (QuotientGroup.mk g) =
      QuotientGroup.mk (Subgroup.inclusion hVU g) := rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The inclusion is injective, as the subgroup defining the quotient is the
restriction of the same `W` in both levels. -/
theorem smallCMResidualSubgroupMap_injective :
    Function.Injective (smallCMResidualSubgroupMap D U V W hVU) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  rw [smallCMResidualSubgroupMap_mk, smallCMResidualSubgroupMap_mk] at hxy
  have hm := QuotientGroup.eq.mp hxy
  exact QuotientGroup.eq.mpr hm

/-- The image of the smaller residual group in the common full deck group. -/
abbrev smallCMResidualSubgroup : Subgroup (SmallCMResidualGroup D U W) :=
  (smallCMResidualSubgroupMap D U V W hVU).range

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The residual subgroup is the image of the original intermediate subgroup. -/
theorem smallCMResidualSubgroup_eq_map :
    smallCMResidualSubgroup D U V W hVU =
      (V.obj.subgroup.subgroupOf U.obj.subgroup).map (QuotientGroup.mk' _) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    induction y using QuotientGroup.induction_on with | H g =>
    exact ⟨Subgroup.inclusion hVU g, g.property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨QuotientGroup.mk (⟨g.val, hg⟩ : V.obj.subgroup), rfl⟩

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The coset index of the residual subgroup is the original level index. -/
theorem smallCMResidualSubgroup_index (hWV : W.obj.subgroup ≤ V.obj.subgroup) :
    (smallCMResidualSubgroup D U V W hVU).index =
      (V.obj.subgroup.subgroupOf U.obj.subgroup).index := by
  rw [smallCMResidualSubgroup_eq_map]
  apply Subgroup.index_map_eq _ QuotientGroup.mk_surjective
  rw [QuotientGroup.ker_mk']
  exact fun _ hx => hWV hx

end ResidualSubgroup

section ReindexCover

variable {k : Type} [NormedField k] [IsUltrametricDist k] [CompleteSpace k]
  {X Y : LocalizedCategory.{0, 0, 0} (K := k)} {p : Y ⟶ X}
  {G H : Type} [Group G] [Group H]

private def reindexDeck (c : AnalyticGaloisCover G p) (e : H ≃* G) : AnalyticGaloisCover H p where
  etale_map := c.etale_map
  surjective := c.surjective
  deck := c.deck.comp e.toMonoidHom
  deck_over g := c.deck_over (e g)
  relation := c.relation
  fst := c.fst
  snd := c.snd
  isPullback := c.isPullback
  covers t := by
    obtain ⟨g, y, h⟩ := c.covers t
    refine ⟨e.symm g, y, ?_⟩
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply] using h
  disjoint_graphs := by
    intro g k hgk
    exact c.disjoint_graphs (e.injective.ne hgk)

end ReindexCover

section IntermediateCover

variable (U V W : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  (hWV : W.obj.subgroup ≤ V.obj.subgroup)
  [(W.obj.subgroup.subgroupOf V.obj.subgroup).Normal]
  [(W.obj.subgroup.subgroupOf U.obj.subgroup).Normal]

local notation "residualMap" => smallCMResidualSubgroupMap D U V W hVU
local notation "deckSubgroup" => smallCMResidualSubgroup D U V W hVU
local notation "equivToSubgroup" => MonoidHom.ofInjective
  (smallCMResidualSubgroupMap_injective D U V W hVU)
local notation "fullCover" => cover U W (hWV.trans hVU) ((rigid) U.obj U.property)
local notation "intermediateCover" => cover V W hWV ((rigid) V.obj V.property)

/-- The normal cover of the intermediate level, indexed by the subgroup of the
full residual deck group. -/
def cmFieldAnalyticIntermediateGaloisCover :
    AnalyticGaloisCover (deckSubgroup) ((anTower).map (smallCMInclusion D hWV)) :=
  reindexDeck intermediateCover (equivToSubgroup).symm

private theorem intermediate_deck_eq (g : SmallCMResidualGroup D V W) :
    (intermediateCover).deck g = (fullCover).deck ((residualMap) g) := by
  rw [cmFieldAnalyticNormalGaloisCover_deck, cmFieldAnalyticNormalGaloisCover_deck]
  induction g using QuotientGroup.induction_on with | H g =>
  rw [smallCMResidualSubgroupMap_mk]
  apply Aut.ext
  apply Iso.ext
  change (anTower).map (smallCMNormalInverseArrow D V W hWV g) =
    (anTower).map (smallCMNormalInverseArrow D U W (hWV.trans hVU) (Subgroup.inclusion hVU g))
  apply (anTower).congr_map
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  rfl

/-- Deck transformations of the intermediate cover are the restriction of the
full deck action to the actual residual subgroup. -/
theorem cmFieldAnalyticIntermediateGaloisCover_deck (g : deckSubgroup) :
    (cmFieldAnalyticIntermediateGaloisCover D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q K U V W hVU hWV).deck g =
      (fullCover).deck (g : SmallCMResidualGroup D U W) := by
  change (intermediateCover).deck ((equivToSubgroup).symm g) = (fullCover).deck g.val
  exact (intermediate_deck_eq D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor q K U V W hVU hWV ((equivToSubgroup).symm g)).trans
    (congrArg (fullCover).deck
      (MonoidHom.apply_ofInjective_symm (smallCMResidualSubgroupMap_injective D U V W hVU) g))

omit [(W.obj.subgroup.subgroupOf V.obj.subgroup).Normal]
  [(W.obj.subgroup.subgroupOf U.obj.subgroup).Normal] in
/-- The two consecutive analytic forgetting maps compose to the normal forgetting map. -/
theorem cmFieldAnalyticIntermediateGaloisCover_comp :
    (anTower).map (smallCMInclusion D hWV) ≫ (anTower).map (smallCMInclusion D hVU) =
      (anTower).map (smallCMInclusion D (hWV.trans hVU)) := by
  rw [← (anTower).map_comp, smallCMInclusion_trans]

end IntermediateCover

/-- Every actual analytic level transporter is étale. -/
theorem cmFieldAnalyticTower_map_etale {U V : SmallCMLevel D} (k : V ⟶ U) :
    etale ((anTower).map k) := by
  let levelEtale {S T : SmallCMLevel D} (a : T ⟶ S) :=
    cmSchemeTower_map_etale_of_dominantCriterion D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor relativeDualSchemeExistence
      relativeDualSchemeGeometry (fun B => (rigid) B.obj B.property)
      DominantUnramifiedEtaleProof.dominantUnramifiedEtale q a
  exact ((cmFieldAnalyticEtaleLevels D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q K levelEtale strongEtaleSmallIndexComparison U).obj (Over.mk k)).prop

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
