import Langlands.BaseChange.KappaJacquetStages
import Langlands.Representation.Parabolic.LocalFieldRefinedJacquetTensorProof

/-! # Determinant-twist operators on refined tensor Jacquet modules -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric
open scoped TensorProduct

universe u uV

variable {F : Type u} [Field F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  (κ : Fˣ →* Circle) (R : ∀ i, Rep.{uV} ℂ (GeneralLinear (B.size i) F))
  (A : ∀ i, Module.End ℂ (R i)) (hA : ∀ i, IsKappaIntertwiner κ (R i).ρ (A i))

local notation "ρ" => FiniteTensor.external (fun i => Rep.ρ (R i))
local notation "A₀" => PiTensorProduct.map A

include hA in
/-- Tensoring the intertwining maps gives covariance under the determinant character
of the block Levi. -/
theorem kappaExternalTensor_covariance (m : B.Levi F) :
    ρ m ∘ₗ A₀ = (leviKappaCharacter κ B m : ℂ) • (A₀ ∘ₗ ρ m) := by
  have hχ : (leviKappaCharacter κ B m : ℂ) =
      ∏ i, (κ (determinant (m i)) : ℂ) := by
    change (Circle.coeHom.comp κ) (determinant (B.leviEmbedding F m)) = _
    rw [Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]
    rfl
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    PiTensorProduct.map_tprod, FiniteTensor.external_tprod]
  have hv (i : Fin B.length) : (R i).ρ (m i) (A i (v i)) =
      (κ (determinant (m i)) : ℂ) • A i ((R i).ρ (m i) (v i)) :=
    LinearMap.congr_fun ((hA i).2 (m i)) (v i)
  simp_rw [hv, MultilinearMap.map_smul_univ, ← hχ]

variable (T : LocalFieldData F)

local notation "ρJ" => T.normalizedRefinedJacquet B S ρ
local notation "AJ" => kappaRefinedJacquetEnd B S κ (kappaExternalTensor_covariance B κ R A hA)
local notation "ρFactors" => FiniteTensor.external (fun i => T.normalizedJacquet (S i) (Rep.ρ (R i)))
local notation "AFactors" => PiTensorProduct.map (fun i => kappaNormalizedJacquetEnd (S i) (hA i))

/-- In the product coordinates on the refined Levi, the Jacquet tensor comparison
conjugates the descended determinant operator to the tensor of the descended factor operators. -/
def KappaRefinedJacquetTensorStatement : Prop :=
  ∃ e : Representation.Equiv ((ρJ).comp (refinedLeviEquiv F B S).toMonoidHom) ρFactors,
    e.toLinearEquiv.conj AJ = AFactors

set_option maxHeartbeats 1000000 in
theorem kappaRefinedJacquetTensor : KappaRefinedJacquetTensorStatement B S κ R A hA T := by
  obtain ⟨⟨e, he⟩⟩ := RefinedJacquetTensor.localFieldRefinedJacquetTensor F T n B S R
  let e' : Representation.Equiv ((ρJ).comp (refinedLeviEquiv F B S).toMonoidHom) ρFactors :=
    Representation.Equiv.mk e.toLinearEquiv fun m => by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
        using e.toIntertwiningMap.isIntertwining' ((refinedLeviEquiv F B S) m)
  refine ⟨e', LinearMap.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := e'.toLinearEquiv.surjective x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ (refinedUnipotent F B S) y
  change e (AJ (refinedJacquetMk B S ρ v)) =
    AFactors (e (refinedJacquetMk B S ρ v))
  rw [kappaRefinedJacquetEnd_mk]
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, PiTensorProduct.map_tprod, he, kappaNormalizedJacquetEnd_mk]
  | add v w hv hw =>
    simp only [map_add, hv, hw]

end Langlands.BaseChange
