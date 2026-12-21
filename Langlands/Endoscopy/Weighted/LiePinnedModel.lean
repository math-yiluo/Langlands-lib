import Langlands.Endoscopy.Weighted.LiePinnedGeneric
import Langlands.GroupScheme.IntegralModel.TorusModelGenericSplitting
import Langlands.GroupScheme.Torus.RelativeGeometry
import Langlands.GroupScheme.Torus.RelativeReductive

/-! # Integral models of the pinned torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open StarActionFiniteStage Ramification.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel

variable {F L K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [Algebra F L]
  [Field K] [Algebra F K] (N : DiagramPinned F K) (H : LocalFieldIntegralModel F N.group)

/-- A closed relative torus of the integral group whose generic fibre is the
    pinned torus, compatibly with its embedding. -/
structure LiePinnedModel where
  torus : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))
  relative : RelativeTorus.IsTorus torus.toGrp
  inclusion : torus.toGrp ⟶ H.group
  closed : IsClosedSubgroup inclusion
  generic : ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj torus).toGrp ≅
    N.pin.torus.toGrp
  comm : H.genericTorusMap torus inclusion = generic.hom ≫ N.pin.inclusion

namespace LiePinnedModel
variable {N H} (P : LiePinnedModel N H) (O : LocalField.TopologicalData F L)

private theorem valuation_extension (F L : Type) [Field F] [Field L] [Algebra F L]
    [ValuativeRel F] [ValuativeRel L] [ValuativeExtension F L] :
    (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) where
  val_isEquiv_comap := by
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

private theorem restrict_extension (F E L : Type) [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [ValuativeRel F] [ValuativeRel L] [ValuativeExtension F L] :
    (ValuativeRel.valuation F).HasExtension
      ((ValuativeRel.valuation L).comap (algebraMap E L)) where
  val_isEquiv_comap := by
    rw [← Valuation.comap_comp, ← IsScalarTower.algebraMap_eq F E L]
    exact (valuation_extension F L).val_isEquiv_comap

/-- Splitting over the integers of the inertia fixed field, with its valuation
    restricted from the given local extension. -/
def Splits : Prop :=
  letI := O.valuativeRel
  letI := O.valuativeExtension
  let E := IntermediateField.fixedField (inertia O F)
  let v := (ValuativeRel.valuation L).comap (algebraMap E L)
  letI := restrict_extension F E L
  IsSplitTorus ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] ↥v.integer)).obj P.torus.toGrp)

private theorem split_over {R B A : Type} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra B A] [Algebra R A] [IsScalarTower R B A]
    (T : GroupScheme (Spec (CommRingCat.of R)))
    (h : IsSplitTorus ((GroupScheme.baseChange (Spec.algebraMap R B)).obj T)) :
    IsSplitTorus ((GroupScheme.baseChange (Spec.algebraMap R A)).obj T) :=
  IsSplitTorus.of_iso (groupTowerIsoOf (algebraBaseMap R B) (algebraBaseMap B A)
    (algebraBaseMap R A) Lie.algebraBaseMap_tower T) (h.baseChange (algebraBaseMap B A))

/-- The unramified generic splitting of the pinned torus. -/
theorem generic_split (h : P.Splits O) :
    IsSplitTorus ((CommGroupScheme.baseChange
      (algebraBaseMap F (IntermediateField.fixedField (inertia O F)))).obj N.pin.torus).toGrp := by
  let := O.valuativeRel
  let := O.valuativeExtension
  let E := IntermediateField.fixedField (inertia O F)
  let v := (ValuativeRel.valuation L).comap (algebraMap E L)
  let := restrict_extension F E L
  have hs := split_over (B := ↥v.integer) (A := E) P.torus.toGrp h
  exact IsSplitTorus.of_iso ((GroupScheme.baseChange (algebraBaseMap F E)).mapIso P.generic.symm ≪≫
    (groupTowerIsoOf (algebraBaseMap ↥𝒪[F] F) (algebraBaseMap F E)
      (algebraBaseMap ↥𝒪[F] E) Lie.algebraBaseMap_tower P.torus.toGrp).symm) hs

/-- The closed model torus splits over the integers of the whole extension. -/
theorem integral_split (h : P.Splits O) :
    letI := O.valuativeRel
    letI := O.valuativeExtension
    letI := valuation_extension F L
    IsSplitTorus ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[L])).obj P.torus.toGrp) := by
  let := O.valuativeRel
  let := O.valuativeExtension
  let := valuation_extension F L
  let E := IntermediateField.fixedField (inertia O F)
  let v := (ValuativeRel.valuation L).comap (algebraMap E L)
  let := restrict_extension F E L
  have : v.HasExtension (ValuativeRel.valuation L) := ⟨Valuation.IsEquiv.refl⟩
  have : IsScalarTower ↥𝒪[F] ↥v.integer ↥𝒪[L] :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (IsScalarTower.algebraMap_apply F E L x.val)
  exact split_over (B := ↥v.integer) (A := ↥𝒪[L]) P.torus.toGrp h

variable [Algebra L K] [IsScalarTower F L K]

/-- The integral model provides the complete character comparison. -/
theorem nonempty_integral (h : P.Splits O) : Nonempty (LiePinnedIntegral O N H) := by
  classical
  let := O.valuativeRel
  let := O.valuativeExtension
  let := valuation_extension F L
  let : IsAffineHom P.torus.toGrp.X.hom := P.relative.isAffineHom
  let : Smooth P.torus.toGrp.X.hom := P.relative.smooth
  obtain ⟨I, hI, ⟨e⟩⟩ := P.integral_split O h
  let := Fintype.ofFinite I
  let i : splitTorus (Spec (CommRingCat.of ↥𝒪[L])) I ⟶ (lieModelExtension O H).group :=
    e.inv ≫ (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[L])).map P.inclusion
  have hi : IsClosedSubgroup i := IsClosedSubgroup.iso_comp e.symm (P.closed.baseChange _)
  let a := IntegralModel.genericTorusIso (K := F) P.torus ↥𝒪[L] L e
  let b : splitTorus (Spec (CommRingCat.of L)) I ≅
      (GroupScheme.baseChange (algebraBaseMap F L)).obj
        ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj P.torus).toGrp :=
    { hom := CommGroupScheme.groupHom a.hom
      inv := CommGroupScheme.groupHom a.inv
      hom_inv_id := congrArg CommGroupScheme.groupHom a.hom_inv_id
      inv_hom_id := congrArg CommGroupScheme.groupHom a.inv_hom_id }
  let f := GroupScheme.baseChange (algebraBaseMap F L)
  refine ⟨LiePinnedIntegral.ofGeneric O N H (P.generic_split O h) i hi
    (b ≪≫ f.mapIso P.generic).symm ?_⟩
  refine (IntegralModel.genericSplitTorusHom_baseChange H P.torus ↥𝒪[L] L e P.inclusion).trans ?_
  change b.hom ≫ f.map (H.genericTorusMap P.torus P.inclusion) =
    (b.hom ≫ f.map P.generic.hom) ≫ f.map N.pin.inclusion
  rw [P.comm, Functor.map_comp, Category.assoc]

end LiePinnedModel
end Langlands.Endoscopy.Weighted
