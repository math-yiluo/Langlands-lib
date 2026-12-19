import Langlands.Global.HermitianUnitaryPlane
import Langlands.Global.HermitianPairingTopology

/-! # Topological identification of the unitary group with a plane stabilizer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Langlands.Shimura Matrix
namespace Langlands.Global.WeilSiegel
namespace IsDiagonalChart

variable {R B D ι : Type} [CommRing R] [Ring B] [Ring D] [Algebra R B] [Algebra R D]
  [Fintype ι] [DecidableEq ι] [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace B] [IsTopologicalRing B] [IsModuleTopology R B]
  [Module.Free R D] [Module.Finite R D]
  {τ : AlgebraInvolution R B} {θ : AlgebraInvolution R D}
  {e : B ≃ₐ[R] Matrix (Option ι) (Option ι) D} {d : Option ι → D}
  (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none)
local notation "W" => (Option ι → D)
local notation "V" => ((ι → D) × D × D)
local notation "E" => h.planeCoordinates b hb
local notation "F" => h.planeEquiv b hb
local notation "H" => planeVectorStabilizer θ (d ∘ some) b

theorem continuous_planeEquiv : Continuous (F) := by
  let : TopologicalSpace D := moduleTopology R D
  let : IsModuleTopology R D := ⟨rfl⟩
  let : ContinuousAdd D := IsModuleTopology.toContinuousAdd R D
  apply continuous_induced_rng.mpr
  apply continuous_pairingIsometry_hom R (extendedFramePair θ (d ∘ some))
    ((H).subtype.comp (F).toMonoidHom)
  intro x
  obtain ⟨y,rfl⟩ := (E).surjective x
  let L : B →ₗ[R] W :=
    { toFun z := e z *ᵥ y.1
      map_add' := by intro z z'; rw [map_add,add_mulVec]
      map_smul' := by intro r z; rw [map_smul,smul_mulVec]; rfl }
  have hl : Continuous fun g : τ.unitary => L g.val.val :=
    (IsModuleTopology.continuous_of_linearMap L).comp
      (Units.continuous_val.comp continuous_subtype_val)
  change Continuous fun g : τ.unitary => (F g).val.val (E y)
  simp only [planeEquiv_apply]
  exact (IsModuleTopology.continuous_of_linearMap (E).toLinearMap).comp
    (hl.prodMk continuous_const)

omit [IsTopologicalRing B] in
theorem continuous_planeEquiv_symm : Continuous (F).symm := by
  let : TopologicalSpace D := moduleTopology R D
  let : IsModuleTopology R D := ⟨rfl⟩
  let : ContinuousAdd D := IsModuleTopology.toContinuousAdd R D
  let : ContinuousAdd B := IsModuleTopology.toContinuousAdd R B
  have hv (v : W) : Continuous fun g : H => e ((F).symm g).val.val *ᵥ v := by
    let L : V →ₗ[R] W := (LinearMap.fst R W D).comp (E).symm.toLinearMap
    have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L
    have he : Continuous fun g : H => g.val.val (E (v,0)) :=
      (continuous_pairingIsometry_eval R (extendedFramePair θ (d ∘ some))
        (E (v,0))).comp continuous_subtype_val
    have hval (g : H) : L (g.val.val (E (v,0))) = e ((F).symm g).val.val *ᵥ v := by
      obtain ⟨g,rfl⟩ := (F).surjective g
      rw [MulEquiv.symm_apply_apply, planeEquiv_apply]
      exact congrArg Prod.fst ((E).symm_apply_apply _)
    exact (hL.comp he).congr (fun g => hval g)
  let C : (Option ι → W) →ₗ[R] B :=
    { toFun f := e.symm (Matrix.of fun i j => f j i)
      map_add' := by
        intro f g
        rw [← map_add]
        rfl
      map_smul' := by
        intro r f
        change e.symm _ = r • e.symm _
        rw [← map_smul]
        rfl }
  have hc : Continuous C := IsModuleTopology.continuous_of_linearMap C
  have hval : Continuous fun g : H => ((F).symm g).val.val := by
    have hs := hc.comp (continuous_pi fun j => hv (Pi.single j 1))
    apply hs.congr
    intro g
    change e.symm (Matrix.of fun i j => (e ((F).symm g).val.val *ᵥ Pi.single j 1) i) = _
    simp only [mulVec_single_one, col_apply]
    exact e.symm_apply_apply _
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  refine ⟨hval,?_⟩
  have hi := hval.comp (continuous_inv (G := H))
  simp only [Function.comp_def, map_inv] at hi
  exact hi

/-- Topological group isomorphism between unitary elements and the stabilizer. -/
def planeHomeomorphism (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none) :
    τ.unitary ≃ₜ* planeVectorStabilizer θ (d ∘ some) b where
  toMulEquiv := h.planeEquiv b hb
  continuous_toFun := h.continuous_planeEquiv b hb
  continuous_invFun := h.continuous_planeEquiv_symm b hb

end IsDiagonalChart
end Langlands.Global.WeilSiegel
