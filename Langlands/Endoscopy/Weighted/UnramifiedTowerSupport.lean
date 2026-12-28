import Langlands.Endoscopy.Weighted.StageLieLattice
import Langlands.Endoscopy.Weighted.UnramifiedCoveringStage
import Langlands.Endoscopy.Weighted.GeometricIntegralPoint

/-! # Comparing integral translates along an unramified tower -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
open scoped TensorProduct
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "Ω" => SeparableClosure F
local notation "BC" E => GroupScheme.baseChange (algebraBaseMap F E)
namespace GeometricLie
variable {E K : IntermediateField F (SeparableClosure F)}

/-- Extend a point along an inclusion of intermediate fields in the separable closure. -/
def pointAlong (h : E ≤ K) (G : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints (baseChanged F E G) →* rationalPoints (baseChanged F K G) :=
  (baseChangeCoeffEquiv F K G).symm.toMonoidHom.comp
    ((G.affinePointMap (CommAlgCat.ofHom (IntermediateField.inclusion h))).comp
      (baseChangeCoeffEquiv F E G).toMonoidHom)

theorem towerPoint_pointAlong (h : E ≤ K) (g : rationalPoints (baseChanged F E G)) :
    towerPoint Ω G (pointAlong h G g) = towerPoint Ω G g := by
  rw [towerPoint_val, towerPoint_val]
  simp only [pointAlong, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
  rfl

theorem pointAlong_map (h : E ≤ K) {H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (g : rationalPoints (baseChanged F E G)) :
    pointAlong h H (rationalPoints.map ((BC E).map f) g) =
      rationalPoints.map ((BC K).map f) (pointAlong h G g) := by
  apply towerPoint_injective K H
  rw [towerPoint_pointAlong, towerPoint_map, towerPoint_map, towerPoint_pointAlong]

end GeometricLie

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F
local notation "R" => fixedFieldIntegers F

namespace RationalLie
variable [IsAffineHom G.X.hom]
private local instance affine {E : Type u} [Field E] [Algebra F E] :
    IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F E)))
private local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
private local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

set_option maxHeartbeats 2200000 in
private theorem image_mem (K : IntermediateField F Ω) (O : Type u) [CommRing O] [IsDomain O]
    [Algebra O K] [IsFractionRing O K] [Algebra ↥𝒪[F] O] [Algebra ↥𝒪[F] K]
    [IsScalarTower ↥𝒪[F] O K] [IsScalarTower ↥𝒪[F] F K]
    (hO : ∀ a : O, 0 ≤ LocalField.algebraicExtensionAddValuation F Ω (algebraMap O K a : Ω))
    (M : IntegralModel ↥𝒪[F] F G) (hM : M.IsSmooth) (x : Space (baseChanged F K G))
    (hx : (GenericLie.equiv O (baseChanged F K G)).symm x ∈ (M.baseChange O K).lieLattice) :
    towerImage K G x ∈ geometricLattice M := by
  let : Smooth M.group.X.hom := hM
  let e := (Lie.smoothKernelScalarExtension M.group O).trans
    (Lie.kernelBaseChangeLinearEquiv ↥𝒪[F] O M.group O).symm
  let d := GenericLie.equiv O (baseChanged F K G)
  obtain ⟨z, hz⟩ := ((M.baseChange O K).mem_lieLattice (d.symm x)).mp hx
  obtain ⟨u, rfl⟩ := e.surjective z
  rw [← d.apply_symm_apply x, ← hz]
  clear hz
  induction u using TensorProduct.inductionOn with
  | add v w hv hw =>
    rw [LinearEquiv.map_add e, LinearMap.map_add, LinearEquiv.map_add d, map_add]
    exact add_mem_geometricLattice M hv hw
  | tmul a X =>
    have he : e (a ⊗ₜ[↥𝒪[F]] X) = a • M.lieModuleBaseChange (A := O) (B := K) X := by
      unfold e
      rw [LinearEquiv.trans_apply, Lie.smoothKernelScalarExtension_tmul, map_smul]
      rfl
    rw [he, LinearMap.map_smul (M.baseChange O K).lieMap, GenericLie.smul_def,
      LinearEquiv.map_smul d, M.lieMap_baseChange,
      GenericLie.baseChange_apply, LinearEquiv.apply_symm_apply]
    let y := (GenericLie.equiv ↥𝒪[F] G) (M.lieMap X)
    rw [LinearMap.map_smulₛₗ (towerImage K G)]
    change (algebraMap O K a : Ω) • towerImage K G (extend K y) ∈ _
    rw [towerImage_extend]
    apply smul_extend_mem_geometricLattice M (hO a)
    change (GenericLie.equiv ↥𝒪[F] G).symm y ∈ M.lieLattice
    unfold y
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨X, rfl⟩

/-- Geometric membership is equivalent to membership over the inertia fixed field. -/
theorem towerImage_unramified_iff [LocallyOfFiniteType G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G) (hM : M.IsSmooth) (x : Space (baseChanged F (L) G)) :
    towerImage (L) G x ∈ geometricLattice M ↔ x ∈ unramifiedLattice M :=
  ⟨mem_unramifiedLattice_of_image M hM x, image_mem (L) (R)
    (fun a => (mem_fixedFieldIntegers_iff_addValuation _).mp a.property) M hM x⟩

end RationalLie

namespace LocalLevi.ToralModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}

/-- Simultaneous field of definition containing a prescribed stage,
covering the pinning quotient and splitting the pinned torus. -/
theorem exists_pair_stage (A : C.ToralModel) (P : UnramifiedStage F)
    (g w : rationalPoints (baseChanged F (L) C.M)) :
    ∃ Q : UnramifiedStage F, P.K ≤ Q.K ∧ Q.Covers π ∧
      IsSplitTorus (baseChanged F Q.K C.P.torus.toGrp) ∧
      ∃ a b : rationalPoints (baseChanged F Q.K C.M),
        towerPoint Ω C.M a = towerPoint Ω C.M g ∧ towerPoint Ω C.M b = towerPoint Ω C.M w := by
  let : IsAffine C.M.X.left := isAffine_of_isAffineHom C.M.X.hom
  obtain ⟨U, hu⟩ := A.exists_splitting_stage
  obtain ⟨V, hv, -⟩ := UnramifiedStage.exists_covering π 1 one_pos
  let W : UnramifiedStage F :=
    { K := P.K ⊔ U.K ⊔ V.K
      unramified := (finiteUnramifiedMaximality F _).mp
        (sup_le (sup_le P.le_inertia U.le_inertia) V.le_inertia) }
  obtain ⟨J, hj, a, ha⟩ := towerPoint_finite W g
  obtain ⟨Q, hq, b, hb⟩ := towerPoint_finite J w
  have hw := hj.trans hq
  have hpu : P.K ⊔ U.K ≤ Q.K := le_trans le_sup_left hw
  refine ⟨Q, le_trans le_sup_left hpu, le_trans hv (le_trans le_sup_right hw),
    WeilProductRestriction.isSplitTorus_of_le (le_trans le_sup_right hpu) hu,
    pointAlong hq C.M a, b, ?_, hb⟩
  rw [towerPoint_pointAlong, ha]

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
