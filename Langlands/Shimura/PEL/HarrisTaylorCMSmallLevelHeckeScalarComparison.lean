import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelHeckePullback
import Langlands.Shimura.RestrictedLevelScalarExtension

/-! # Hecke comparison along a scalar extension of small-level presheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Shimura.SmallLevelGaloisTower

open CompactOpenLevel RestrictedLevelColimit LevelHecke
open Langlands.Cohomology (baseChangeRepresentation)

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}
  {k L : Type} [Field k] [Field L] [Algebra k L] {Γ : Type} [Monoid Γ]
  (F : σ.SmallLevelCategoryᵒᵖ ⥤ ModuleCat.{0} k)
  (H : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} L) Γ)

local notation "small" => σ.LevelSufficientlySmall
local notation "Gf" => σ.FiniteAdelicPoints
local notation "Ftriv" => F ⋙ trivialModuleAction k
local notation "H₀" => H ⋙ Action.forget (ModuleCat.{0} L) Γ
local notation "extend" => extensionUsingAlgebra (inferInstance : Algebra k L)

/-- The fixed-vector comparison descends along a transporter-natural isomorphism after
extending coefficients. -/
theorem towerFixedVectorComparison_of_scalarExtensionIso (hF : IsLevelTrivial F)
    (α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅ H₀) (hfix : TowerFixedVectorComparison H) :
    TowerFixedVectorComparison (Ftriv) := by
  let H' := (F ⋙ ModuleCat.extendScalars (algebraMap k L)) ⋙ trivialModuleAction L
  have hfix' : TowerFixedVectorComparison H' :=
    towerFixedVectorComparison_of_iso (F := H') H α hfix
  intro U
  exact (fixedVectorComparison_scalarExtension_iff (L := L) F hF U).mp (hfix' U)

variable (hF : IsLevelTrivial F) (hH : IsLevelTrivial H)

local notation "repF" => (towerAction (Ftriv) (isLevelTrivial_trivialModuleAction F hF)).V.representation
local notation "repH" => (towerAction H hH).V.representation

/-- Express the level comparison with the tensor products of the chosen algebra instance. -/
def comparisonUsingAlgebra
    (α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅ H₀) : F ⋙ extend ≅ H₀ :=
  eqToIso (congrArg (fun T => F ⋙ T) extensionUsingAlgebra_eq) ≪≫ α

/-- A natural comparison on scalar-extended level modules gives an equivalence of the
base-changed tower representation with the other tower representation. -/
def towerRepresentationBaseChangeEquivOfIso
    (α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅ H₀) :
    (baseChangeRepresentation L (repF)).Equiv (repH) := by
  let α' := comparisonUsingAlgebra F H α
  let e₁ := (colimitScalarExtensionRepresentationEquiv F hF (L := L)).symm
  let e : (baseChangeRepresentation L (repF)).Equiv
      ((smoothRep (F ⋙ extend) (isLevelTrivial_extension F hF)).representation.comp
        (inverseOppositeHom σ)) :=
    Representation.Equiv.mk e₁.toLinearEquiv (fun g => e₁.isIntertwining' (inverseOppositeHom σ g))
  let e₂ := ((RestrictedLevelColimit.functor small (ModuleCat.{0} L) ⋙
    Action.forget (ModuleCat.{0} L) Gfᵐᵒᵖ).mapIso α').toLinearEquiv
  exact e.trans (Representation.Equiv.mk e₂
    (fun g => congrArg ModuleCat.Hom.hom (translate_map α'.hom (inverseOppositeHom σ g))))

variable (U : σ.SmallLevelCategory)

local notation "Kᵤ" => inverseOpposite U.obj

/-- At a pure tensor coming from a level, the tower comparison is the level comparison followed
by the other tower's colimit leg. -/
theorem towerRepresentationBaseChangeEquivOfIso_tmul_ι
    (α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅ H₀) (a : L) (x : F.obj (op U)) :
    towerRepresentationBaseChangeEquivOfIso F H hF hH α (a ⊗ₜ[k] (ι F U).hom x) =
      (ι (H₀) U).hom (((comparisonUsingAlgebra F H α).app (op U)).hom.hom (a ⊗ₜ[k] x)) := by
  let α' := comparisonUsingAlgebra F H α
  let E := colimitScalarExtensionIso F (L := L)
  have hι : (extend).map (ι F U) ≫ E.hom = ι (F ⋙ extend) U := by
    rw [← ι_colimitScalarExtensionIso_inv F U, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := congrArg (fun f => ModuleCat.Hom.hom f (a ⊗ₜ[k] x)) hι
  change E.hom.hom (a ⊗ₜ[k] (ι F U).hom x) = (ι (F ⋙ extend) U).hom (a ⊗ₜ[k] x) at h
  change (RestrictedLevelColimit.map α'.hom).hom (E.hom.hom (a ⊗ₜ[k] (ι F U).hom x)) =
    (ι (H₀) U).hom ((α'.hom.app (op U)).hom (a ⊗ₜ[k] x))
  rw [h]
  exact congrArg (fun f => ModuleCat.Hom.hom f (a ⊗ₜ[k] x)) (ι_map α'.hom U)

/-- The level fixed vectors in the two towers are identified after scalar extension. -/
def towerFixedVectorsBaseChangeEquivOfIso
    (α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅ H₀) :
    L ⊗[k] fixedVectors (repF) (Kᵤ).subgroup ≃ₗ[L] fixedVectors (repH) (Kᵤ).subgroup :=
  (LevelHecke.fixedVectorsBaseChangeEquiv L (repF)
      (towerAction (Ftriv) (isLevelTrivial_trivialModuleAction F hF)).V.isSmooth (Kᵤ).subgroup).trans
    (fixedVectorsEquiv (towerRepresentationBaseChangeEquivOfIso F H hF hH α) (Kᵤ).subgroup)

/-- The comparison of fixed vectors intertwines every double-coset operator. -/
theorem towerFixedVectorsBaseChangeEquivOfIso_doubleCoset
    (α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅ H₀) (g : Gf)
    (t : L ⊗[k] fixedVectors (repF) (Kᵤ).subgroup) :
    towerFixedVectorsBaseChangeEquivOfIso F H hF hH U α
      ((doubleCosetOperator k (Kᵤ) (fixedVectors (repF) (Kᵤ).subgroup) g).baseChange L t) =
      doubleCosetOperator L (Kᵤ) (fixedVectors (repH) (Kᵤ).subgroup) g
        (towerFixedVectorsBaseChangeEquivOfIso F H hF hH U α t) := by
  let e := towerRepresentationBaseChangeEquivOfIso F H hF hH α
  let hs := (towerAction (Ftriv) (isLevelTrivial_trivialModuleAction F hF)).V.isSmooth
  let e₀ := LevelHecke.fixedVectorsBaseChangeEquiv L (repF) hs (Kᵤ).subgroup
  change fixedVectorsMap e.toIntertwiningMap (Kᵤ).subgroup
      (e₀ ((doubleCosetOperator k (Kᵤ) (fixedVectors (repF) (Kᵤ).subgroup) g).baseChange L t)) =
    (doubleCoset (Kᵤ) g : LevelHeckeAlgebra L (Kᵤ).subgroup) •
      fixedVectorsMap e.toIntertwiningMap (Kᵤ).subgroup (e₀ t)
  rw [fixedVectorsBaseChangeEquiv_doubleCoset L (repF) hs]
  exact fixedVectorsMap_heckeAct e.toIntertwiningMap (Kᵤ).subgroup (Kᵤ).subgroup
    (doubleCoset (Kᵤ) g) (e₀ t)

variable {V : Type} [AddCommGroup V] [Module k V] (π : Representation k Gf V)

/-- A transporter-natural scalar extension preserves and reflects occurrence in the
fixed-vector level Hecke multiplicity. -/
theorem nontrivial_towerHeckeHom_iff_of_scalarExtensionIso
    (_α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅ H₀) (_hπ : IsSmooth π)
    [Module.Finite k (fixedVectors π (Kᵤ).subgroup)] :
    Nontrivial (fixedVectors (baseChangeRepresentation L π) (Kᵤ).subgroup →ₗ[
      LevelHeckeAlgebra L (Kᵤ).subgroup] fixedVectors (repH) (Kᵤ).subgroup) ↔
    Nontrivial (fixedVectors π (Kᵤ).subgroup →ₗ[LevelHeckeAlgebra k (Kᵤ).subgroup]
      fixedVectors (repF) (Kᵤ).subgroup) :=
  LevelHecke.nontrivial_heckeHom_iff_of_baseChange (Kᵤ)
    (LevelHecke.fixedVectorsBaseChangeEquiv L π _hπ (Kᵤ).subgroup)
    (towerFixedVectorsBaseChangeEquivOfIso F H hF hH U _α)
    (LevelHecke.fixedVectorsBaseChangeEquiv_doubleCoset L π _hπ (Kᵤ))
    (towerFixedVectorsBaseChangeEquivOfIso_doubleCoset F H hF hH U _α)

section LevelModule

local notation "Hk" => LevelHeckeAlgebra k (Kᵤ).subgroup

/-- The Hecke action on the level module via its fixed-vector comparison. -/
@[instance_reducible]
def levelModuleHeckeAction (hF : IsLevelTrivial F) (hfixF : TowerFixedVectorComparison (Ftriv)) :
    Module Hk (F.obj (op U)) :=
  (towerFixedLegEquiv (Ftriv) (isLevelTrivial_trivialModuleAction F hF) hfixF U).toAddEquiv.module Hk

theorem levelModuleHeckeAction_isScalarTower (hF : IsLevelTrivial F)
    (hfixF : TowerFixedVectorComparison (Ftriv)) :
    letI := levelModuleHeckeAction F U hF hfixF
    IsScalarTower k Hk (F.obj (op U)) := by
  let := levelModuleHeckeAction F U hF hfixF
  let leg := towerFixedLegEquiv (Ftriv) (isLevelTrivial_trivialModuleAction F hF) hfixF U
  refine ⟨fun a t x => leg.injective ?_⟩
  change leg (leg.symm ((a • t) • leg x)) = leg (a • leg.symm (t • leg x))
  rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply, smul_assoc]

/-- The fixed-vector comparison at a level is Hecke-linear for the transported action. -/
def levelModuleFixedVectorsHeckeEquiv (hF : IsLevelTrivial F)
    (hfixF : TowerFixedVectorComparison (Ftriv)) :
    letI := levelModuleHeckeAction F U hF hfixF
    (F.obj (op U)) ≃ₗ[Hk]
      fixedVectors (towerAction (Ftriv) (isLevelTrivial_trivialModuleAction F hF)).V.representation
        (Kᵤ).subgroup :=
  (towerFixedLegEquiv (Ftriv) (isLevelTrivial_trivialModuleAction F hF) hfixF U).toAddEquiv.linearEquiv Hk

/-- For a fixed-vector comparison on the original tower, the extended level is identified
with the fixed vectors of the tower on the other side of a natural comparison. -/
def levelModuleFixedVectorsBaseChangeEquivOfIso
    (hF : IsLevelTrivial F) (hfixF : TowerFixedVectorComparison (Ftriv))
    (α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅ H₀) :
    L ⊗[k] (F.obj (op U)) ≃ₗ[L] fixedVectors (repH) (Kᵤ).subgroup :=
  let leg := towerFixedLegEquiv (Ftriv) (isLevelTrivial_trivialModuleAction F hF) hfixF U
  (leg.baseChange k L _ _).trans (towerFixedVectorsBaseChangeEquivOfIso F H hF hH U α)

/-- The extended level comparison agrees with the natural isomorphism at that level
followed by the comparison with fixed vectors. -/
theorem levelModuleFixedVectorsBaseChangeEquivOfIso_apply
    (hF : IsLevelTrivial F) (hfixF : TowerFixedVectorComparison (Ftriv))
    (hfixH : TowerFixedVectorComparison H)
    (α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅ H₀)
    (t : L ⊗[k] (F.obj (op U))) :
    levelModuleFixedVectorsBaseChangeEquivOfIso F H hH U hF hfixF α t =
      towerFixedLegEquiv H hH hfixH U
        (((comparisonUsingAlgebra F H α).app (op U)).hom.hom t) := by
  let baseTower := towerAction (Ftriv) (isLevelTrivial_trivialModuleAction F hF)
  let leg := towerFixedLegEquiv (Ftriv) (isLevelTrivial_trivialModuleAction F hF) hfixF U
  let e := towerRepresentationBaseChangeEquivOfIso F H hF hH α
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    apply Subtype.ext
    change e ((LevelHecke.fixedVectorsBaseChangeEquiv L baseTower.V.representation
        baseTower.V.isSmooth (Kᵤ).subgroup) ((leg.baseChange k L _ _) (a ⊗ₜ[k] x))).1 =
      (towerFixedLegEquiv H hH hfixH U (((comparisonUsingAlgebra F H α).app (op U)).hom.hom
        (a ⊗ₜ[k] x))).1
    rw [LevelHecke.coe_fixedVectorsBaseChangeEquiv, LinearEquiv.baseChange_tmul,
      LinearMap.baseChange_tmul, Submodule.subtype_apply, towerFixedLegEquiv_apply_coe,
      towerFixedLegEquiv_apply_coe]
    exact towerRepresentationBaseChangeEquivOfIso_tmul_ι F H hF hH U α a x
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The level comparison after scalar extension is compatible with every double coset. -/
theorem levelModuleFixedVectorsBaseChangeEquivOfIso_doubleCoset
    (hF : IsLevelTrivial F) (hfixF : TowerFixedVectorComparison (Ftriv))
    (α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅ H₀) (g : Gf)
    (t : L ⊗[k] (F.obj (op U))) :
    letI _levelAction := levelModuleHeckeAction F U hF hfixF
    letI _levelTower := levelModuleHeckeAction_isScalarTower F U hF hfixF
    levelModuleFixedVectorsBaseChangeEquivOfIso F H hH U hF hfixF α
      ((doubleCosetOperator k (Kᵤ) (F.obj (op U)) g).baseChange L t) =
    doubleCosetOperator L (Kᵤ) (fixedVectors (repH) (Kᵤ).subgroup) g
      (levelModuleFixedVectorsBaseChangeEquivOfIso F H hH U hF hfixF α t) := by
  let := levelModuleHeckeAction F U hF hfixF
  let := levelModuleHeckeAction_isScalarTower F U hF hfixF
  let leg := towerFixedLegEquiv (Ftriv) (isLevelTrivial_trivialModuleAction F hF) hfixF U
  let x := doubleCosetOperator k (Kᵤ) (F.obj (op U)) g
  let baseRep := (towerAction (Ftriv) (isLevelTrivial_trivialModuleAction F hF)).V.representation
  let y := doubleCosetOperator k (Kᵤ) (fixedVectors baseRep (Kᵤ).subgroup) g
  have h : leg.toLinearMap.comp x = y.comp leg.toLinearMap := by
    apply LinearMap.ext
    intro u
    exact (levelModuleFixedVectorsHeckeEquiv F U hF hfixF).map_smul (doubleCoset (Kᵤ) g) u
  have hL : (leg.toLinearMap.baseChange L).comp (x.baseChange L) =
      (y.baseChange L).comp (leg.toLinearMap.baseChange L) := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, h]
  let e := towerFixedVectorsBaseChangeEquivOfIso F H hF hH U α
  change e ((leg.toLinearMap.baseChange L).comp (x.baseChange L) t) =
    doubleCosetOperator L (Kᵤ) (fixedVectors (repH) (Kᵤ).subgroup) g
      (e (leg.toLinearMap.baseChange L t))
  rw [hL, LinearMap.comp_apply]
  exact towerFixedVectorsBaseChangeEquivOfIso_doubleCoset F H hF hH U α g
    (leg.toLinearMap.baseChange L t)

end LevelModule

end Langlands.Shimura.SmallLevelGaloisTower
