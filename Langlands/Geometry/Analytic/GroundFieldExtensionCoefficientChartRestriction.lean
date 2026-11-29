import Langlands.Geometry.Analytic.GroundFieldExtensionTowerChartRestriction

/-! # Restricting the analytic coefficient lift to a chart domain -/

noncomputable section

universe u v z

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Analytic.SpaceOverField

open _root_.CategoryTheory Set CompleteUltrametricField CompatibleAtlasPresentation
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField
open IndexedAffinoidAtlas IndexedAffinoidAtlas.GroundFieldExtension
open PresentedAffinoidAlgebra PresentedAffinoidAlgebra.GroundFieldExtension

variable {K L : CompleteUltrametricField.{u}}

private abbrev Q (F : CompleteUltrametricField.{u}) :
    F.CompatibleCategory.{u, v} ⥤ F.CompatibleAnalyticCategory.{u, v} :=
  localizationFunctor

private theorem localizedTowerComparison {M : CompleteUltrametricField.{u}} (f : K ⟶ L) (g : L ⟶ M)
    (r : K ⟶ M) (hr : f ≫ g = r) (A : K.CompatibleCategory.{u, v}) :
    letI := f.normedAlgebra
    letI := g.normedAlgebra
    letI := r.normedAlgebra
    letI := scalarTower_of_comp_eq f g r hr
    (Q M).map (towerCompatibleHom K L M A.presentation.atlas :
      (compatibleExtend r).obj A ⟶ (compatibleExtend g).obj ((compatibleExtend f).obj A)) =
      eqToHom (congrArg (fun s => (localizedExtend.{u, v} s).obj ((Q K).obj A)) hr.symm) ≫
        (Q M).map ((compatibleExtendComp f g).hom.app A) := by
  subst r
  exact (Category.id_comp _).symm

variable (e : K ⟶ L) (A : K.CompatibleCategory.{u, v})
  (S : letI := e.normedAlgebra; (atlas K L A.presentation.atlas).localDomainFamily)

local notation "a" => AffinoidAtlasPresentation.atlas (CompatibleAtlasPresentation.presentation A)
local notation "B" => Functor.obj (compatibleExtend e) A

/-- The chosen local-domain representative of a chart in the saturated scalar extension. -/
abbrev scalarExtendedChartRepresentative :
    letI := e.normedAlgebra
    LocalDomain (atlas K L A.presentation.atlas) := by
  letI := e.normedAlgebra
  exact saturatedRepresentative (atlas K L a) S

/-- The chosen chart domain of a scalar-extended presentation, with the
algebra of its represented local domain on the greatest chart. -/
abbrev scalarExtendedChartDomainTop : TopChartPresentation.{u, max u v, max u v} L :=
  (B).presentation.saturatedChartDomain S

/-- The full section algebra on the greatest chart of the chosen domain. -/
abbrev scalarExtendedChartDomainAlgebra : PresentedAffinoidAlgebra L :=
  (scalarExtendedChartRepresentative e A S).algebra

/-- The chosen chart domain as an object of the compatible atlas category. -/
abbrev scalarExtendedChartDomain : L.CompatibleCategory.{u, v} :=
  ⟨(scalarExtendedChartDomainTop e A S).presentation⟩

/-- The chart-domain inclusion into the scalar extension of the original atlas. -/
def scalarExtendedChartDomainInclusion :
    scalarExtendedChartDomain e A S ⟶ B :=
  (B).presentation.saturatedChartDomainInclusion S

variable (c : letI := e.normedAlgebra; (scalarExtendedChartRepresentative e A S).domain.FiniteRationalCover)

/-- The section subgroup of the finite cover of the chosen chart domain. -/
abbrev scalarExtendedChartCoverSectionSubgroup : Subgroup (CoefficientAutomorphisms e) := by
  letI := e.normedAlgebra
  let W := scalarExtendedChartRepresentative e A S
  let i : A.presentation.atlas.Index := W.index
  let D : Domain L (chartAlgebra K L a i) := W.domain
  let c' : D.FiniteRationalCover := c
  exact domainCoverSectionSubgroup K L ((a).algebra i) c'

variable (τ : CoefficientAutomorphisms e) (hτ : τ⁻¹ ∈ scalarExtendedChartCoverSectionSubgroup e A S c)

local notation "U" => scalarExtendedChartRepresentative e A S
local notation "d" => coefficientFieldMap (e := e) (τ⁻¹)
local notation "P" => scalarExtendedChartDomainTop e A S
local notation "C" => scalarExtendedChartDomain e A S
local notation "I" => scalarExtendedChartDomainInclusion e A S
local notation "D" => scalarExtendedChartDomainAlgebra e A S

private abbrev inverseCoverOperator : ↥(scalarExtendedChartCoverSectionSubgroup e A S c) :=
  ⟨τ⁻¹, hτ⟩

local notation "σ" => inverseCoverOperator e A S c τ hτ

/-- The restricted coefficient lift on the chart domain has field component
given by the inverse automorphism. This is its compatible strong map component. -/
def coefficientChartDomainRestriction : C ⟶ (compatibleExtend d).obj C := by
  letI := e.normedAlgebra
  letI := (d).normedAlgebra
  letI := scalarTower_of_comp_eq e d e (comp_coefficientFieldMap (e := e) τ⁻¹)
  have h := coefficientLocalDomain_admissible e A (U).index («U» := (U).domain) c σ
  exact towerChartDomainRestriction K L L a S S h

local notation "R" => coefficientChartDomainRestriction e A S c τ hτ

private abbrev compatibleCoefficientExtend : L.CompatibleCategory.{u, v} ⥤ L.CompatibleCategory.{u, v} :=
  compatibleExtend d

private abbrev localizedCoefficientExtend :
    L.CompatibleAnalyticCategory.{u, v} ⥤ L.CompatibleAnalyticCategory.{u, v} :=
  localizedExtend d

local notation "F" => compatibleCoefficientExtend e τ
local notation "E" => localizedCoefficientExtend e τ

private def coefficientTowerHom : B ⟶ (F).obj B := by
  letI := e.normedAlgebra
  letI := (d).normedAlgebra
  letI := scalarTower_of_comp_eq e d e (comp_coefficientFieldMap (e := e) τ⁻¹)
  exact towerCompatibleHom K L L a

local notation "T" => coefficientTowerHom e A τ

set_option maxHeartbeats 400000 in
private theorem coefficientRestriction_strongSquare :
    R ≫ (F).map I = I ≫ T := by
  let := e.normedAlgebra
  let := (d).normedAlgebra
  let := scalarTower_of_comp_eq e d e (comp_coefficientFieldMap (e := e) τ⁻¹)
  let h := coefficientLocalDomain_admissible e A (U).index («U» := (U).domain) c σ
  exact towerChartDomainRestriction_comp_inclusion K L L a S S h Subset.rfl

set_option maxHeartbeats 400000 in
private theorem coefficientTowerHom_localized :
    (Q L).map T = coefficientLiftMap e ((Q K).obj A) τ :=
  (localizedTowerComparison e d e (comp_coefficientFieldMap (e := e) τ⁻¹) A).trans
    (coefficientLiftMap_onPresentation e A τ).symm

private theorem localizedRestrictionSquare (f : L ⟶ L) {X Y : L.CompatibleCategory.{u, v}}
    (i : X ⟶ Y) (r : X ⟶ (compatibleExtend f).obj X) (t : Y ⟶ (compatibleExtend f).obj Y)
    (h : r ≫ (compatibleExtend f).map i = i ≫ t) :
    (Q L).map r ≫ (localizedExtend f).map ((Q L).map i) = (Q L).map i ≫ (Q L).map t := by
  rw [localizedExtend_map, ← Functor.map_comp, h, Functor.map_comp]

set_option maxHeartbeats 400000 in
/-- The localized map component of the restricted lift commutes with the
chart-domain inclusion into the scalar extension. -/
theorem coefficientChartDomainRestriction_comp_inclusion :
    (Q L).map R ≫ (E).map ((Q L).map I) =
      (Q L).map I ≫ coefficientLiftMap e ((Q K).obj A) τ :=
  (localizedRestrictionSquare d I R T (coefficientRestriction_strongSquare e A S c τ hτ)).trans
    (congrArg ((Q L).map I ≫ ·) (coefficientTowerHom_localized e A τ))

set_option maxHeartbeats 400000 in
/-- The restricted lift is admissible at the greatest charts of its source
and target. The target retains the original greatest chart index. -/
theorem coefficientChartDomainRestriction_admissible :
    (R).baseMap '' range ((C).presentation.atlas.chart (P).topChart) ⊆
      range (((F).obj C).presentation.atlas.chart (P).topChart) := by
  let := e.normedAlgebra
  let := (d).normedAlgebra
  let := scalarTower_of_comp_eq e d e (comp_coefficientFieldMap (e := e) τ⁻¹)
  let h := coefficientLocalDomain_admissible e A (U).index («U» := (U).domain) c σ
  exact towerChartDomainRestriction_admissible K L L a S S h

set_option maxHeartbeats 400000 in
/-- Pullback on the full represented section algebra, using the bounded
greatest-chart pullback and the scalar embedding for the inverse operator. -/
def coefficientChartDomainSectionPullback :
    BoundedRingHom D D := by
  letI := e.normedAlgebra
  letI := (d).normedAlgebra
  letI := scalarTower_of_comp_eq e d e (comp_coefficientFieldMap (e := e) τ⁻¹)
  let h := coefficientLocalDomain_admissible e A (U).index («U» := (U).domain) c σ
  exact towerChartDomainSectionPullback K L L a S S h

set_option maxHeartbeats 1000000 in
/-- The greatest-chart pullback is the bounded local-domain pullback of the
analytic coefficient lift on the chosen representative. -/
theorem coefficientChartDomainSectionPullback_eq_domainPullback :
    letI := e.normedAlgebra
    coefficientChartDomainSectionPullback e A S c τ hτ =
      coefficientDomainSectionPullback e A (U).index («U» := (U).domain) c σ := by
  let := e.normedAlgebra
  let := (d).normedAlgebra
  let := scalarTower_of_comp_eq e d e (comp_coefficientFieldMap (e := e) τ⁻¹)
  let h := coefficientLocalDomain_admissible e A (U).index («U» := (U).domain) c σ
  exact towerChartDomainSectionPullback_eq K L L a S S h

section OpenSubgroup

variable {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (ρ : G →* CoefficientAutomorphisms e)
  (hρ : ∀ t : L, Continuous (fun g : G => (ρ g).val t))

/-- The common open subgroup for the chosen chart-domain cover. -/
abbrev scalarExtendedChartCoverSectionOpenSubgroup : OpenSubgroup G := by
  letI := e.normedAlgebra
  let i : A.presentation.atlas.Index := (U).index
  let V : Domain L (chartAlgebra K L a i) := (U).domain
  let c' : V.FiniteRationalCover := c
  exact domainCoverSectionOpenSubgroup K L ((a).algebra i) c' ρ hρ

theorem mem_scalarExtendedChartCoverSectionOpenSubgroup (g : G) :
    g ∈ scalarExtendedChartCoverSectionOpenSubgroup e A S c ρ hρ ↔
      ρ g ∈ scalarExtendedChartCoverSectionSubgroup e A S c := by
  let := e.normedAlgebra
  exact mem_domainCoverSectionOpenSubgroup K L ((a).algebra (U).index)
    («U» := (U).domain) c ρ hρ g

variable (g : ↥(scalarExtendedChartCoverSectionOpenSubgroup e A S c ρ hρ))

private theorem inv_inverseOperator_mem :
    ((ρ (Subtype.val g))⁻¹)⁻¹ ∈ scalarExtendedChartCoverSectionSubgroup e A S c := by
  simpa only [inv_inv] using
    (mem_scalarExtendedChartCoverSectionOpenSubgroup e A S c ρ hρ _).mp (Subtype.property g)

set_option maxHeartbeats 1000000 in
/-- The pullback of the inverse analytic action on the full chart-domain
sections equals the operator descended from the common open subgroup. -/
theorem coefficientChartDomainSectionPullback_eq_openDomainSectionMap :
    letI := e.normedAlgebra
    coefficientChartDomainSectionPullback e A S c (ρ (Subtype.val g))⁻¹
        (inv_inverseOperator_mem e A S c ρ hρ g) =
      openDomainSectionMap K L ((a).algebra (U).index) c ρ hρ g := by
  let := e.normedAlgebra
  have h := inv_inverseOperator_mem e A S c ρ hρ g
  refine (coefficientChartDomainSectionPullback_eq_domainPullback
    e A S c (ρ (Subtype.val g))⁻¹ h).trans ?_
  have hσ : inverseCoverOperator e A S c (ρ (Subtype.val g))⁻¹ h =
      ⟨ρ (Subtype.val g),
        (mem_scalarExtendedChartCoverSectionOpenSubgroup e A S c ρ hρ _).mp
          (Subtype.property g)⟩ :=
    Subtype.ext (inv_inv _)
  exact (congrArg (coefficientDomainSectionPullback e A (U).index c) hσ).trans
    (coefficientDomainSectionPullback_eq_openDomainSectionMap e A (U).index c ρ hρ g)

end OpenSubgroup

end Langlands.Analytic.SpaceOverField
