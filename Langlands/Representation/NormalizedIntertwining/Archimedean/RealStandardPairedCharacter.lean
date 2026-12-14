import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPairedCharacterCoordinates
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockHarishChandra
import Langlands.Representation.Archimedean.RealStandardJacquetExponent
import Langlands.Representation.Archimedean.ComplexStandardCentralCharacter

/-! # The specified normalized character of real standard modules -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.Algebra
open Langlands.LocalFactor.Archimedean Langlands.Automorphic.ComplexPlaceParameter
open RealBlockPosition RealStandardJacquetExponent
open GramFormula (realPositionExponent)
open private realLieEquiv realLieEquiv_single eval_isJacquet from Langlands.Representation.Archimedean.RealStandardJacquetExponent
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}
private theorem ordinary_inclusion (X : (glReal n).complexLieAlgebra) :
    realLieEquiv n (realOrdinaryLieMatrix n X) = complexInclusion (glReal n) X := by
  induction X using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z X =>
    apply (Kostant.toGL n).injective
    rw [LieEquiv.coe_coe, realOrdinaryLieMatrix_tmul, realLieEquiv, LieEquiv.trans_apply, LieEquiv.apply_symm_apply,
      complexInclusion_tmul]
    funext u
    rw [Kostant.toGL_tmul]
    rfl

variable (ds : List RealBlock)
local notation "π" => realStandardLie n ds
local notation "A" => LieHom.comp π (LieEquiv.toLieHom (realLieEquiv n))
local notation "V" => kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)
local notation "L" => kFiniteEval (realStandardModule n ds) 1

private theorem standard_matrix_character (z : VermaGL.center n) :
    envelopingAction A z.val = algebraMap ℂ (Module.End ℂ V)
      (VermaShifted.character n (shiftedExponent n ds) z) := by
  obtain ⟨c,hc⟩ := Kostant.hasInfinitesimalCharacter_comp (realLieEquiv n).symm
    (realStandardLie_hasInfinitesimalCharacter n ds) z.val z.property
  change envelopingAction A z.val = _ at hc
  have hmat (i j : Fin n) : envelopingAction A (VermaGL.unitU n i j) = π (1 ⊗ₜ[ℝ] Matrix.single i j 1) := by
    change UniversalEnvelopingAlgebra.lift ℂ A (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single i j 1)) = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, LieEquiv.coe_coe, realLieEquiv_single]
  have hj := eval_isJacquet n ds
  have h := VermaShifted.character_apply_functional n (shiftedExponent n ds) (envelopingAction A) L
    (fun i j hij w => by
      rw [hmat]
      apply hj.1 _ _ w
      intro p q hpq
      apply Matrix.single_apply_of_ne
      rintro ⟨rfl,rfl⟩
      exact (not_le_of_gt hij) hpq)
    (fun i w => by rw [hmat]; exact (hj.2 i w).1) z
  by_cases hv : ∃ v : V, v ≠ 0
  · obtain ⟨v,hv⟩ := hv
    have hl := RealStandardCentralGrowth.kFiniteEval_one_ne_zero hv
    obtain ⟨u,hu⟩ := Kostant.BorelCentralIdeal.exists_ne_zero_of_ne_zero hl
    specialize h u
    rw [hc, Module.algebraMap_end_apply, map_smul, smul_eq_mul] at h
    rw [hc, mul_right_cancel₀ hu h]
  · apply LinearMap.ext
    intro v
    have he : v = 0 := Classical.byContradiction fun h => hv ⟨v,h⟩
    rw [he, map_zero, map_zero]

variable (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)

/-- The normalized parameter of the real standard module is the list of position exponents. -/
def RealStandardPairedCharacterStatement : Prop :=
  HasSpecifiedInfinitesimalCharacter (glReal n) ((realStandardLie n ds).comp (complexInclusion (glReal n)))
    (realPairedNormalizedCharacter σ hσ (fun i => realPositionExponent ds i))

theorem realStandardPairedCharacter : RealStandardPairedCharacterStatement ds σ hσ := by
  intro z
  rw [realPairedCharacterCoordinates σ hσ _ z]
  have h : UniversalEnvelopingAlgebra.lift ℂ ((π).comp (complexInclusion (glReal n))) =
      (envelopingAction A).comp (LieEnvelopingEquiv.enveloping (realOrdinaryLieMatrix n)).toAlgHom := by
    refine UniversalEnvelopingAlgebra.hom_ext ℂ («L» := (glReal n).complexLieAlgebra) («A» := Module.End ℂ ↥V) ?_
    apply LieHom.ext
    intro X
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      LieEnvelopingEquiv.enveloping_generator, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply,
      LieEquiv.coe_coe, ordinary_inclusion]
  have hs : (fun i : Fin n => realPositionExponent ds i + rho n i) = shiftedExponent n ds := by
    funext i
    simp only [rho, shiftedExponent, add_sub_assoc]
  rw [h, AlgHom.comp_apply, hs]
  exact standard_matrix_character ds (realOrdinaryMatrixCenter n z)

#check RealStandardPairedCharacterStatement
end Langlands.NormalizedIntertwining.Archimedean
