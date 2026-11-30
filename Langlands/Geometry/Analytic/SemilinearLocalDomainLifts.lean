import Langlands.Geometry.Analytic.SemilinearActionLifts
import Langlands.Geometry.Analytic.SemilinearDistinguishedOpenAction

/-! # Restricting semilinear action lifts to compact domains and distinguished opens

A lift of a semilinear action along an arrow is restricted along an
equivariant arrow into its source. A supplied lift on the ambient object of
a compatible presentation restricts to a compact analytic domain of the
saturation, and, when the space is compact, to a distinguished open. -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField.SemilinearActionLift

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor saturationFunctor)
open SaturatedAtlasPresentation (IsDistinguishedOpen)

variable {X Y Z : SpaceOverField.{u, v}} {G : Type z} [Group G] [TopologicalSpace G]
  {ρ : G →* Aut X} {f : Y ⟶ X} (l : SemilinearActionLift ρ f)

private def openSubgroupImage (H : OpenSubgroup (l.subgroup : Subgroup G)) : OpenSubgroup G :=
  ⟨H.toSubgroup.map l.subgroup.toSubgroup.subtype, l.subgroup.isOpen.isOpenMap_subtype_val _ H.isOpen⟩

private theorem openSubgroupImage_le (H : OpenSubgroup (l.subgroup : Subgroup G)) :
    openSubgroupImage l H ≤ l.subgroup := by
  rintro g ⟨a, _, rfl⟩
  exact a.property

/-- Given a lift `l` of `ρ` along `f`, an arrow `j : Z ⟶ Y`, an open subgroup
`H` of the acting subgroup of `l` and a continuous semilinear action `a` of
`H` on `Z` for which `j` is equivariant, the lift of `ρ` along `j ≫ f` whose
acting subgroup is the image of `H` in `G`. -/
def compOverSubgroup (j : Z ⟶ Y) (H : OpenSubgroup (l.subgroup : Subgroup G))
    (a : (H : Subgroup (l.subgroup : Subgroup G)) →* Aut Z)
    (ha : IsContinuousSemilinearAction a)
    (hj : ∀ g : (H : Subgroup (l.subgroup : Subgroup G)),
      (a g).asIso.hom ≫ j = j ≫ (l.action g.val).asIso.hom) :
    SemilinearActionLift ρ (j ≫ f) := by
  let N := openSubgroupImage l H
  let hN := openSubgroupImage_le l H
  let i := Subgroup.inclusion hN
  have hi (g : (N : Subgroup G)) : i g ∈ H := by
    obtain ⟨x, hx, he⟩ := g.property
    exact (show i g = x from Subtype.ext he.symm).symm ▸ hx
  let k := i.codRestrict H.toSubgroup hi
  have hc : Continuous k := (continuous_inclusion hN).subtype_mk hi
  refine ⟨N, a.comp k, ha.comp ⟨k, hc⟩, ?_⟩
  intro g
  calc
    (a (k g)).asIso.hom ≫ (j ≫ f) = ((a (k g)).asIso.hom ≫ j) ≫ f :=
      (Category.assoc _ _ _).symm
    _ = (j ≫ (l.action (k g).val).asIso.hom) ≫ f :=
      congrArg (fun b => b ≫ f) (hj (k g))
    _ = (j ≫ f) ≫ (ρ g.val).asIso.hom := by
      rw [Category.assoc, l.equivariant, Category.assoc]
      rfl

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

private abbrev saturated : SaturatedAtlasPresentation.{u, max u v, max u v} K :=
  saturationFunctor.obj A

private abbrev ambient : SpaceOverField.{u, v} := withField K (localizationFunctor.obj A)

variable [IsTopologicalGroup G] {p : ambient A ⟶ X} (b : SemilinearActionLift ρ p)

/-- A lift of `ρ` along `p` from the ambient object of `A` restricts to a
compact analytic domain `D` of the saturation: the lift along
`semilinearDomainArrow A D ≫ p` whose acting subgroup is the image in `G` of
the stabilizer of `D` in the acting subgroup of the given lift. -/
def restrictCompactDomain (D : (saturated A).AnalyticDomain) (hD : IsCompact D.carrier) :
    SemilinearActionLift ρ (semilinearDomainArrow A D ≫ p) :=
  b.compOverSubgroup (semilinearDomainArrow A D)
    (compactDomainOpenStabilizer A b.action b.continuousAction D hD)
    (compactDomainAction A D b.action b.continuousAction hD)
    (isContinuousSemilinearAction_compactDomainAction A D b.action b.continuousAction hD)
    (compactDomainAction_comm A D b.action b.continuousAction hD)

variable [CompactSpace A.presentation.space]

/-- When the space of `A` is compact, a lift of `ρ` along `p` from the
ambient object of `A` restricts to a distinguished open `U`: the lift along
the composite of the domain arrow of `U` with `p` whose acting subgroup is
the image in `G` of the stabilizer of the compact analytic complement of `U`
in the acting subgroup of the given lift. -/
def restrictDistinguishedOpen (U : Set A.presentation.space)
    (hU : IsDistinguishedOpen (SaturatedAtlasPresentation.localizationFunctor.obj (saturated A)) U) :
    SemilinearActionLift ρ (semilinearDomainArrow A (distinguishedOpenDomain A U hU) ≫ p) :=
  b.compOverSubgroup (semilinearDomainArrow A (distinguishedOpenDomain A U hU))
    (distinguishedOpenOperators A U hU b.action b.continuousAction)
    (distinguishedOpenAction A U hU b.action b.continuousAction)
    (isContinuousSemilinearAction_distinguishedOpenAction A U hU b.action b.continuousAction)
    (distinguishedOpenAction_comm A U hU b.action b.continuousAction)

end Langlands.Analytic.SpaceOverField.SemilinearActionLift
