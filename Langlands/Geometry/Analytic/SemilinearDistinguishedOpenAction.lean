import Langlands.Geometry.Analytic.DistinguishedOpenRestriction
import Langlands.Geometry.Analytic.SemilinearCompactDomainAction

/-! # Continuous operators on a distinguished open of a compact space -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor saturationFunctor)
open SaturatedAtlasPresentation (IsDistinguishedOpen)

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

private abbrev saturated : SaturatedAtlasPresentation.{u, max u v, max u v} K :=
  saturationFunctor.obj A

private abbrev ambient : SpaceOverField.{u, v} := withField K (localizationFunctor.obj A)

variable (U : Set A.presentation.space)
  (hU : IsDistinguishedOpen (SaturatedAtlasPresentation.localizationFunctor.obj (saturated A)) U)

/-- The actual open domain of the distinguished open. -/
def distinguishedOpenDomain : (saturated A).AnalyticDomain :=
  (saturated A).openDomain U hU.1

private def complementDomain : (saturated A).AnalyticDomain := ⟨Uᶜ, hU.2⟩

variable {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace A.presentation.space]
  (ρ : G →* Aut (ambient A)) (hρ : IsContinuousSemilinearAction ρ)

private theorem isCompact_complementDomain :
    IsCompact (complementDomain A U hU).carrier := by
  have h : IsOpen U := hU.1
  exact h.isClosed_compl.isCompact

/-- The operators preserving the compact analytic complement form an
open subgroup. -/
def distinguishedOpenOperators : OpenSubgroup G :=
  compactDomainOpenStabilizer A ρ hρ (complementDomain A U hU)
    (isCompact_complementDomain A U hU)

private theorem operators_preserve_distinguishedOpen
    (g : distinguishedOpenOperators A U hU ρ hρ) :
    underlyingMap (ρ g.1).asIso.hom '' (distinguishedOpenDomain A U hU).carrier =
      (distinguishedOpenDomain A U hU).carrier := by
  have hc := (mem_compactDomainOpenStabilizer A ρ hρ (complementDomain A U hU)
    (isCompact_complementDomain A U hU) g.1).mp g.2
  change underlyingMap (ρ g.1).asIso.hom '' Uᶜ = Uᶜ at hc
  change underlyingMap (ρ g.1).asIso.hom '' U = U
  let e := TopCat.homeoOfIso (underlyingSpaceFunctor.mapIso (ρ g.1).asIso)
  calc
    e '' U = e '' (Uᶜ)ᶜ := congrArg (fun V : Set A.presentation.space => e '' V) (compl_compl U).symm
    _ = (e '' Uᶜ)ᶜ := image_compl_eq e.bijective
    _ = U := by rw [show e '' Uᶜ = Uᶜ from hc, compl_compl]

/-- The full stabilizer of the complement acts on the actual open
domain by semilinear analytic automorphisms. -/
def distinguishedOpenAction :
    distinguishedOpenOperators A U hU ρ hρ →*
      Aut (withField K (localizationFunctor.obj (semilinearDomainAtlas A
        (distinguishedOpenDomain A U hU)))) :=
  semilinearDomainAction A (distinguishedOpenDomain A U hU)
    (ρ.comp (distinguishedOpenOperators A U hU ρ hρ).toSubgroup.subtype)
    (operators_preserve_distinguishedOpen A U hU ρ hρ)

theorem distinguishedOpenAction_comm (g : distinguishedOpenOperators A U hU ρ hρ) :
    (distinguishedOpenAction A U hU ρ hρ g).asIso.hom ≫
        semilinearDomainArrow A (distinguishedOpenDomain A U hU) =
      semilinearDomainArrow A (distinguishedOpenDomain A U hU) ≫ (ρ g.1).asIso.hom :=
  semilinearDomainAction_comm A (distinguishedOpenDomain A U hU) _ _ g

/-- The restricted action on the distinguished open has the full
affinoid test continuity. -/
theorem isContinuousSemilinearAction_distinguishedOpenAction :
    IsContinuousSemilinearAction (distinguishedOpenAction A U hU ρ hρ) :=
  isContinuousSemilinearAction_semilinearDomainAction A (distinguishedOpenDomain A U hU) _ _
    (hρ.comp ⟨(distinguishedOpenOperators A U hU ρ hρ).toSubgroup.subtype, continuous_subtype_val⟩)

end Langlands.Analytic.SpaceOverField
