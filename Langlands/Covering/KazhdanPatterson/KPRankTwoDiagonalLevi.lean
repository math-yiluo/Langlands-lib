import Langlands.Global.GeneralLinearStandardFamilyBlockHeights
import Langlands.Global.LocalWavePacketParabolicIsoTransport
import Langlands.Global.AdelicBlockScalarModulus
import Langlands.Representation.Induction.NormalizerPermutationTransport
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
  Langlands.Global.GeneralLinearGroupPoints Langlands.Global.AdelicBlockEisensteinGeometry
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.GeneralLinear.BlockShape

variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin 2) 𝕜
local notation "B" => singletons 2
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 B
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "p" => StandardParabolicFamily.p (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
local notation "wt" => blockShapeWeight B
local notation "PB" => blockParabolicScheme (Fin 2) 𝕜 wt
local notation "MB" => blockLeviScheme (Fin 2) 𝕜 wt
local notation "pB" => blockParabolicHom (Fin 2) 𝕜 wt
local notation "lB" => blockLeviInclusion F B
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := smoothStatement (Fin 2) 𝕜
private local instance : IsAffine (PB).X.left := blockParabolic_isAffine F B
private local instance : LocallyOfFiniteType (PB).X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (isClosedSubgroup_blockParabolicHom (Fin 2) 𝕜 wt)
private local instance : IsAffine (MB).X.left :=
  have := (blockLevi_isConnectedReductive F B).isAffineHom
  isAffine_of_isAffineHom (MB).X.hom
private local instance : LocallyOfFiniteType (MB).X.hom :=
  have := (blockLevi_isConnectedReductive F B).smooth
  inferInstance
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

omit [NumberField F] in
theorem singletonBlockIndex_empty : (J).val = ∅ := by
  have hu : (B).uncuts = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [(B).uncuts_card, singletons_length, Nat.sub_self]
  change blockSimpleRoots F B = ∅
  simp [blockSimpleRoots, hu]

private theorem blocks_injective : Function.Injective (leviPointsHom (F := F) B) := by
  have : IsClosedImmersion (l ≫ p).hom.hom.left :=
    ((family F 2).isCompatible J).levi.isClosedSubgroup.comp
      ((family F 2).isCompatible J).parabolic.isClosedSubgroup
  intro x y h
  apply (isClosedEmbedding_map F M G (l ≫ p)).injective
  apply (adelicHomeomorph F 2).injective
  rw [← leviEmbedding_leviPointsHom, ← leviEmbedding_leviPointsHom, h]

theorem diagonalLevi_commute (x y : AdelicGroupPoints F M) : Commute x y := by
  apply blocks_injective F
  rw [map_mul, map_mul]
  generalize leviPointsHom B x = a
  generalize leviPointsHom B y = b
  rw [← singletonLevi_singletonLeviUnits (Adeles F) a,
    ← singletonLevi_singletonLeviUnits (Adeles F) b, ← map_mul, ← map_mul, mul_comm]

/-- The diagonal idèles as points of the standard Levi. -/
def diagonalLevi : (Fin 2 → Ideles F) →* AdelicGroupPoints F M :=
  (MulEquiv.ofBijective (leviPointsHom B)
    ⟨blocks_injective F, surjective_leviPointsHom B⟩).symm.toMonoidHom.comp
      (singletonLevi (Adeles F))

theorem diagonalLevi_blocks (z : Fin 2 → Ideles F) :
    leviPointsHom B (diagonalLevi F z) = singletonLevi (Adeles F) z :=
  (MulEquiv.ofBijective (leviPointsHom B)
    ⟨blocks_injective F, surjective_leviPointsHom B⟩).apply_symm_apply _

theorem diagonalLevi_surjective : Function.Surjective (diagonalLevi F) := by
  intro m
  refine ⟨singletonLeviUnits (Adeles F) (leviPointsHom B m), blocks_injective F ?_⟩
  rw [diagonalLevi_blocks, singletonLevi_singletonLeviUnits]

theorem diagonalLevi_matrix (z : Fin 2 → Ideles F) :
    (adelicHomeomorph F 2 (map F P G p (map F M P l (diagonalLevi F z)))).val =
      Matrix.diagonal fun i => (z i : Adeles F) := by
  rw [← map_comp_apply_of_hom, ← leviEmbedding_leviPointsHom, diagonalLevi_blocks,
    leviEmbedding_singletonLevi_val]

theorem diagonalLevi_log (z : Fin 2 → Ideles F) (i : Fin 2) :
    characterLog F P (map F M P l (diagonalLevi F z)) (blockCharacter F B i) =
      Real.log ((IdeleAbsoluteValue.full F (z i) : ℝ≥0) : ℝ) := by
  rw [characterLog_map_blockCharacter, diagonalLevi_blocks]
  change Real.log ((determinantNorm F 1 (AdelicGL.scalar F 1 (z i)) : ℝ≥0) : ℝ) = _
  rw [determinantNorm_scalar, pow_one]

omit [NumberField F] in
private theorem leviIso_eq : (leviIso F B).hom ≫ lB = l ≫ (parabolicIso F B).hom := by
  let e := pB
  let : Mono e.hom.hom := Over.mono_of_mono_left _
  let : Mono e := (Grp.forget _).mono_of_mono_map (f := e) (by change Mono e.hom.hom; infer_instance)
  apply (cancel_mono e).mp
  simp only [e, Category.assoc, parabolicIso_hom_comp, leviIso_hom_comp]

/-- The half modulus in the adelic normalization at a diagonal pair. -/
theorem diagonalLevi_halfModulus (z : Fin 2 → Ideles F) :
    parameterPower F P (halfModulusParameter F P) (map F M P l (diagonalLevi F z)) =
      (Real.sqrt (((IdeleAbsoluteValue.full F (z 0) : ℝ≥0) : ℝ) /
        ((IdeleAbsoluteValue.full F (z 1) : ℝ≥0) : ℝ)) : ℂ) := by
  rw [← parameterRestrict_halfModulusParameter_iso (parabolicIso F B),
    parameterPower_levi_iso (parabolicIso F B) (leviIso F B) (leviIso_eq F),
    AdelicBlockScalarModulus.parameterPower_halfModulus_of_blockScalar F B _ z
      (by rw [matrixLeviPoint_leviIso, diagonalLevi_blocks]; intro i; rfl),
    matrixLeviPoint_leviIso, diagonalLevi_blocks, coe_leviHalfCharacter, Real.coe_sqrt,
    leviCharacter_apply]
  change (Real.sqrt (((∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j => i < j),
    determinantNorm F 1 (AdelicGL.scalar F 1 (z i)) ^ 1 /
    determinantNorm F 1 (AdelicGL.scalar F 1 (z j)) ^ 1 : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) = _
  simp only [Fin.prod_univ_two, Finset.prod_filter]
  simp only [show (0 : Fin 2) < 1 by decide, show ¬ (1 : Fin 2) < 0 by decide, lt_self_iff_false,
    ite_true, ite_false, one_mul, mul_one, determinantNorm_scalar, pow_one,
    Units.val_div_eq_div_val, NNReal.coe_div]

/-- Evaluation of the relative first block parameter on the diagonal. -/
theorem diagonalLevi_relative (z : Fin 2 → Ideles F) :
    realParameterPairing F P (relativeBlockParameter F B 0)
      (characterLog F P (map F M P l (diagonalLevi F z))) =
      (Real.log ((IdeleAbsoluteValue.full F (z 0) : ℝ≥0) : ℝ) -
        Real.log ((IdeleAbsoluteValue.full F (z 1) : ℝ≥0) : ℝ)) / 2 := by
  rw [realParameterPairing_relativeBlockParameter]
  simp only [singletons_length, Fin.sum_univ_two, diagonalLevi_log]
  push_cast
  ring

end Langlands.KazhdanPatterson.RankTwoMoments
