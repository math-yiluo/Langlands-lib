import Langlands.Geometry.Building.TameDescent.UnramifiedUpperActionComparison
import Langlands.Geometry.Building.TameDescent.IntegralSplitTorusContainment
import Langlands.GroupScheme.IntegralModel.ConnectedFibreDescent

/-! # A chart through a point fixed by extended split torus units -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.KPBuildingDatum

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G}

private local instance : Algebra ↥𝒪[k] (fixedFieldIntegers k) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation k) (vA := fixedFieldValuation k)

private local instance : IsScalarTower ↥𝒪[k] (fixedFieldIntegers k) (inertiaFixedField k) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation k) (vA := fixedFieldValuation k)

/-- The neutral model through an upper unit-fixed point places the split
source in the torus of a translated chart through the original point. -/
theorem UnramifiedFixedBuildingData.exists_containing_split_torus_chart
    (Q : D.UnramifiedFixedBuildingData) (hD : D.SatisfiesGroupAxioms)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (i : S.toGrp ⟶ G)
    (hi : IsSplitSubtorus i) (z : D.base.ReducedBuilding)
    (hz : IsFixedByUnramifiedTorusUnits k i (Q.emb z)) :
    ∃ (g : rationalPoints G) (f : S ⟶ D.base.S) (y : D.base.Apartment),
      CommGroupScheme.groupHom f ≫ D.base.i ≫ (G.innerIso g).hom = i ∧
      D.base.translatedApartmentMap g y = z := by
  obtain ⟨g, y, hgy⟩ := D.base.exists_smul_apartmentMap z
  have hy : D.base.translatedApartmentMap g y = z := hgy
  have hs : ({y} : Set D.base.Apartment).Nonempty := Set.singleton_nonempty y
  have hb : D.base.IsBoundedSubset {y} := fun a => by simp
  let Ω := BuildingModelIndex.ofApartment g {y} hs hb
  have hΩ : Ω.val = D.base.translatedApartmentMap g '' {y} := rfl
  have hsub : IsNonemptyBoundedApartmentSubset D.base.toValuationBuildingData Ω.val :=
    ⟨g, {y}, hs, hb, hΩ⟩
  have hzΩ : Ω.val = {z} := by rw [hΩ, Set.image_singleton, hy]
  let N := D.models.model Ω
  let T := D.models.torus Ω g {y} hΩ
  have hT := hD.bruhatTitsGroupSchemes.torus_clause Ω g {y} hΩ
  let B : UnitFixedIntegralTorusData N.neutral (D.base.i ≫ (G.innerIso g).hom) :=
    { torus := T.torus
      isSplit := hT.1.1
      inclusion := T.inclusion
      closed := hT.1.2
      genericIso := CommGroupScheme.isoOfGroupIso T.genericIso
      generic_comm := T.generic_comm }
  obtain ⟨E, hE⟩ := Q.models
  obtain ⟨W, hW, -, ⟨e⟩, -, -, -⟩ := hE Ω hsub
  let Z := Q.emb '' Ω.val
  have hZ : ∀ w ∈ Z, IsFixedByUnramifiedTorusUnits k i w := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hzΩ, Set.mem_singleton_iff] at hv
    rwa [hv]
  have hN : characterValuationKernel (MaximalUnramified.valuation k)
        (baseChanged k (inertiaFixedField k) G) ⊓
      fixingSubgroup (rationalPoints (baseChanged k (inertiaFixedField k) G)) Z ≤
      N.full.baseChangeUnramified.integralPoints := by
    rw [e.integralPoints_eq, hW]
    exact le_rfl
  let A := unitFixedNeutralTorusData i hi N Z hZ hN
  let : ConnectedSpace N.neutral.specialFibre.X.left :=
    N.neutral.hasConnectedSpecialFibre_of_hasConnectedFibres N.neutral_connectedFibres
  obtain ⟨r, f, hr, hf⟩ := A.exists_integral_conjugate_factor B N.neutral_smooth hT.2
  have hr' : r ∈ BuildingModelFamily.zeroFixer D.base Ω :=
    (hD.bruhatTitsGroupSchemes.neutral_points Ω) ▸ hr
  have hfix : r • z = z := D.base.apartment.mem_pointwiseFixer.mp hr'.1 z (by simp [hzΩ])
  refine ⟨r * g, f, y, ?_, ?_⟩
  · rw [innerIso_mul_hom, ← Category.assoc, ← Category.assoc]
    exact hf
  · change (r * g) • D.base.apartmentMap y = z
    rwa [mul_smul, hgy]

end Langlands.Geometry.Building.KPBuildingDatum
