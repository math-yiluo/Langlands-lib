import Langlands.BaseChange.CyclicJacquetSteinbergCuts
import Langlands.Representation.Parabolic.CharacterTwistEquivalences
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation

/-! # Jacquet cuts of determinant twists of centered Steinberg -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Unramified
open scoped BigOperators

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

private theorem blockTensor_detTwist {n : ℕ} (B : BlockShape n) (χ : F.Carrierˣ →* ℂˣ)
    {V : Fin B.length → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i)) :
    B.blockTensor (fun i => twist (χ.comp determinant) (σ i)) =
      twist ((χ.comp determinant).comp (B.leviEmbedding F.Carrier)) (B.blockTensor σ) := by
  ext m v
  change FiniteTensor.external (fun i => twist (χ.comp determinant) (σ i)) m
      (PiTensorProduct.tprod ℂ v) =
    (χ (determinant (B.leviEmbedding F.Carrier m)) : ℂ) •
      FiniteTensor.external σ m (PiTensorProduct.tprod ℂ v)
  rw [FiniteTensor.external_tprod, FiniteTensor.external_tprod]
  change PiTensorProduct.tprod ℂ (fun i =>
      (χ (determinant (m i)) : ℂ) • σ i (m i) (v i)) =
    (χ (determinant (B.leviEmbedding F.Carrier m)) : ℂ) •
      PiTensorProduct.tprod ℂ (fun i => σ i (m i) (v i))
  rw [(PiTensorProduct.tprod ℂ).map_smul_univ,
    Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]
  simp

/-- In the normalized Jacquet tensor of a determinant-twisted centered
Steinberg representation, each cut carries the same determinant character
as the original row, in addition to the real cut exponent. -/
def CyclicJacquetSteinbergTwistStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (d : ℕ)
    (B : BlockShape (d + 1)) (χ : F.Carrierˣ →* ℂˣ),
    Nonempty (((T).normalizedJacquet B
      (twist (χ.comp determinant) (CyclicCenteredSteinberg.steinberg.{u, v} F d).representation)).Equiv
      (B.blockTensor (fun i =>
        twist (χ.comp determinant) (twist ((T).determinantPowerCharacter (B.size i)
          (cyclicSteinbergCutExponent (d + 1) (∑ j with j < i, B.size j) (B.size i)))
          (cyclicSteinbergAtRank.{u, v} F (B.size i) (B.positive i)).representation))))

theorem cyclicJacquetSteinbergTwist : CyclicJacquetSteinbergTwistStatement.{u, v} := by
  intro p hp F d B χ
  let ρ := (CyclicCenteredSteinberg.steinberg.{u, v} F d).representation
  let χG : GeneralLinear (d + 1) F.Carrier →* ℂˣ := χ.comp determinant
  have hN : B.unipotentSubgroup F.Carrier ≤ χG.ker := by
    intro g hg
    change χ (determinant g) = 1
    rw [B.determinant_eq_one_of_mem_unipotentSubgroup hg, map_one]
  let eχ := B.normalizedJacquetOfCharacterTwistEquiv ((T).leviModulus B) χG hN ρ
  obtain ⟨e⟩ := cyclicJacquetSteinbergCuts.{u, v} p F d B
  exact ⟨eχ.trans ((twistEquiv _ e).trans
    (equivOfRepresentationEq (blockTensor_detTwist F B χ _).symm))⟩

end Langlands.BaseChange
