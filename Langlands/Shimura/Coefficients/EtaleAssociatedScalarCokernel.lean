import Langlands.Shimura.Coefficients.EtaleAssociatedScalarExtension
import Langlands.Shimura.Coefficients.VaryingCoverScalarCokernel

/-! # Scalar cokernels of associated sheaves -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.Geometry Langlands.Geometry.EtaleCohomologyAction

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
variable {X : Scheme.{u}} {G : Type u} [Group G] (Y : Action X.Etale G)
variable (hY : IsFiniteGeometricTorsor X Y) (a : S)
variable {M : Action (ModuleCat.{u} R) G} {N : Action (ModuleCat.{u} S) G}
variable (q : ((ModuleCat.extendScalars.{u, u, u} φ).mapAction G).obj M ⟶ N)

set_option hygiene false in
local notation "P" => ((ModuleCat.extendScalars.{u, u, u} φ).mapAction G).obj M
local notation "F" => etaleAssociatedFunctor X Y
local notation "A" => (sheafExtendScalars φ X).obj ((F).obj M)
local notation "B" => (F).obj P
local notation "D" => (constantAssociatedExtendScalarsComparison φ X Y).app M

variable (e : cokernel (a • 𝟙 (P).V) ≅ N.V)
variable (hq : cokernel.π (a • 𝟙 (P).V) ≫ e.hom = q.hom)

include hq in
private theorem scalarAction_comp : (a • 𝟙 P) ≫ q = 0 := by
  apply Action.hom_injective
  change (a • 𝟙 (P).V) ≫ q.hom = 0
  rw [← hq, ← Category.assoc, cokernel.condition, zero_comp]

include hY hq in
private theorem associatedQuotientCondition : (F).map (a • 𝟙 (P)) ≫ (F).map q = 0 := by
  have := etaleAssociatedFunctorPreservesFiniteColimits (R := S) X Y hY
  rw [← (F).map_comp, scalarAction_comp φ a q e hq, (F).map_zero]

private def associatedQuotientColimit :
    IsColimit (CokernelCofork.ofπ ((F).map q) (associatedQuotientCondition φ Y hY a q e hq)) := by
  have := etaleAssociatedFunctorPreservesFiniteColimits (R := S) X Y hY
  let s := a • 𝟙 P
  let w : s ≫ q = 0 := scalarAction_comp φ a q e hq
  let L := Action.forget (ModuleCat.{u} S) G
  have wL : L.map s ≫ L.map q = 0 := congrArg Action.Hom.hom w
  have hL : IsColimit (CokernelCofork.ofπ (L.map q) wL) :=
    IsColimit.ofIsoColimit (cokernelIsCokernel (a • 𝟙 (P).V)) (Cofork.ext e hq)
  have hC : IsColimit (CokernelCofork.ofπ q w) :=
    isColimitOfReflects L ((isColimitMapCoconeCoforkEquiv' L w).symm hL)
  exact isColimitCoforkMapOfIsColimit' F w hC

private def associatedQuotientIso : cokernel (a • 𝟙 B) ≅ (F).obj N := by
  have hs : (F).map (a • 𝟙 (P)) = a • 𝟙 B := by
    exact (etaleAssociatedFunctor_map_smul X Y a (𝟙 (P))).trans
      (congrArg (a • ·) ((F).map_id (P)))
  exact cokernelIsoOfEq hs.symm ≪≫
    (cokernelIsCokernel ((F).map (a • 𝟙 (P)))).coconePointUniqueUpToIso
      (associatedQuotientColimit φ Y hY a q e hq)

private theorem associatedQuotientIso_projection :
    cokernel.π (a • 𝟙 B) ≫ (associatedQuotientIso φ Y hY a q e hq).hom = (F).map q := by
  rw [associatedQuotientIso, Iso.trans_hom, ← Category.assoc, π_comp_cokernelIsoOfEq_hom]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom _
    (associatedQuotientColimit φ Y hY a q e hq) WalkingParallelPair.one

private def associatedStageScalarIso : cokernel (a • 𝟙 A) ≅ cokernel (a • 𝟙 B) := by
  have := isIso_constantAssociatedExtendScalarsComparison φ X Y hY M
  exact cokernel.mapIso _ _ (asIso D) (asIso D) (by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])

private theorem associatedStageScalarIso_projection :
    cokernel.π (a • 𝟙 A) ≫ (associatedStageScalarIso φ Y hY a (M := M)).hom =
      D ≫ cokernel.π (a • 𝟙 B) := by
  rw [associatedStageScalarIso, cokernel.mapIso_hom]
  exact cokernel.π_desc _ _ _

/-- The scalar cokernel of an extended associated sheaf is the associated
sheaf of a module quotient presenting the scalar cokernel equivariantly. -/
def etaleAssociatedScalarCokernelIso : cokernel (a • 𝟙 A) ≅ (F).obj N :=
  associatedStageScalarIso φ Y hY a ≪≫ associatedQuotientIso φ Y hY a q e hq

/-- The comparison sends the cokernel projection to the given coefficient
quotient after the canonical scalar extension map. -/
@[reassoc] theorem etaleAssociatedScalarCokernelIso_projection :
    cokernel.π (a • 𝟙 A) ≫ (etaleAssociatedScalarCokernelIso φ Y hY a q e hq).hom =
      D ≫ (F).map q := by
  rw [etaleAssociatedScalarCokernelIso, Iso.trans_hom, ← Category.assoc,
    associatedStageScalarIso_projection, Category.assoc, associatedQuotientIso_projection]

end Langlands.Shimura.Coefficients
