import Langlands.Group.GL.BlockDeterminant
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.DeterminantTwist
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockRestriction

/-!
# Determinant twists of normalized block inductions

Multiplying a section by `|det|_F^s` adds `s` to each inducing exponent.
The determinant character is trivial on the compact subgroup, and its derivative adds
the same scalar to the Lie algebra action as in a twist of a single block.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear LeviTensor

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem detCharacter_leviEmbedding (z : ℂ) (m : B.Levi F) :
    detCharacter F N z (B.leviEmbedding F m) = ∏ i, detCharacter F (B.size i) z (m i) := by
  have hdet : determinant (B.leviEmbedding F m) = ∏ i, determinant (m i) := by
    simpa only [BlockShape.leviInParabolic_val, BlockShape.leviProjection_section] using
      determinant_blockParabolic B (B.leviInParabolic F m)
  have hnorm : normalizedDeterminantAbs F N (B.leviEmbedding F m) =
      ∏ i, normalizedDeterminantAbs F (B.size i) (m i) := by
    change normalizedAbsUnits F (determinant (B.leviEmbedding F m)) =
      ∏ i, normalizedAbsUnits F (determinant (m i))
    rw [hdet, map_prod]
  simp only [detCharacter, hnorm, Units.coe_prod, NNReal.coe_prod]
  exact ofReal_prod_cpow _ _ (fun i => NNReal.coe_nonneg _) z

private theorem leviPower_const (z : ℂ) (m : B.Levi F) :
    FlatSection.leviPower B (fun _ => z) m = detCharacter F N z (B.leviEmbedding F m) := by
  rw [detCharacter_leviEmbedding]
  simp only [FlatSection.leviPower, Shahidi.complexPower_apply, detCharacter]

private theorem slice_determinantTwist (t : Fin B.length → ℂ) (s : ℝ)
    (f : Langlands.GeneralLinear N F → ℂ) (g : Langlands.GeneralLinear N F) :
    slice B (t + fun _ => (s : ℂ)) (determinantTwist s f) g =
      detCharacter F N s g • slice B t f g := by
  funext m
  simp only [slice, Pi.smul_apply, smul_eq_mul, FlatSection.inducingCharacter_add, leviPower_const,
    determinantTwist_apply, detCharacter_mul]
  field_simp [detCharacter_ne_zero, inducingCharacter_ne_zero]

private theorem determinantTwist_mem_covariantFunctions {π : Blocks F B}
    {t : Fin B.length → ℂ} (s : ℝ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ covariantFunctions π t) :
    determinantTwist s f ∈ covariantFunctions π (t + fun _ => (s : ℂ)) := by
  refine ⟨fun u hu g => ?_, fun g => ?_⟩
  · have hχ : detCharacter F N (s : ℂ) u = 1 := by
      simp [detCharacter,
        normalizedDeterminantAbs_upperUnipotent (B.unipotentSubgroup_le_upperUnipotent hu)]
    rw [determinantTwist_apply, determinantTwist_apply, detCharacter_mul, hχ, one_mul, hf.1 u hu g]
  · rw [slice_determinantTwist]
    exact (leviProduct π).smul_mem _ (hf.2 g)

private theorem determinantTwist_mem_inducedSpace {π : Blocks F B}
    {t : Fin B.length → ℂ} (s : ℝ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedSpace π t) :
    determinantTwist s f ∈ inducedSpace π (t + fun _ => (s : ℂ)) := by
  refine ⟨determinantTwist_smooth s hf.1, fun Xs => ?_⟩
  induction Xs using List.reverseRecOn generalizing f with
  | nil => exact determinantTwist_mem_covariantFunctions s (hf.2 [])
  | append_singleton Xs X ih =>
    rw [iteratedRightDerivative_append]
    change iteratedRightDerivative F Xs (rightDerivative (matrixModel F N) X
      (determinantTwist s f)) ∈ _
    rw [determinantTwist_rightDerivative s X hf.1]
    exact ih ((inducedSpace π t).add_mem (rightDerivative_mem_inducedSpace hf X)
      ((inducedSpace π t).smul_mem _ hf))

private theorem inducedSpace_map_determinantTwist (π : Blocks F B)
    (t : Fin B.length → ℂ) (s : ℝ) :
    (inducedSpace π t).map (determinantTwist s).toLinearMap =
      inducedSpace π (t + fun _ => (s : ℂ)) := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact determinantTwist_mem_inducedSpace s hf
  · intro f hf
    refine ⟨determinantTwist (-s) f, ?_, ?_⟩
    · have h := determinantTwist_mem_inducedSpace (-s) hf
      have ht : (t + fun _ => (s : ℂ)) + (fun _ => ((-s : ℝ) : ℂ)) = t := by
        ext i
        simp only [Pi.add_apply, Complex.ofReal_neg, add_neg_cancel_right]
      rwa [ht] at h
    · rw [← determinantTwist_symm]
      exact (determinantTwist s).apply_symm_apply f

/-- Determinant multiplication identifies the compact-finite induction at `t`
with that at the uniformly shifted exponent `t + s`. -/
def inducedDeterminantTwistKFinite (π : Blocks F B) (t : Fin B.length → ℂ) (s : ℝ) :
    inducedKFinite π t ≃ₗ[ℂ] inducedKFinite π (t + fun _ => (s : ℂ)) :=
  determinantTwistKFinite s (inducedSpace_map_determinantTwist π t s)

theorem inducedDeterminantTwistKFinite_rep (π : Blocks F B) (t : Fin B.length → ℂ) (s : ℝ)
    (k : Matrix.unitaryGroup (Fin N) F) (v : inducedKFinite π t) :
    inducedRep π (t + fun _ => (s : ℂ)) k (inducedDeterminantTwistKFinite π t s v) =
      inducedDeterminantTwistKFinite π t s (inducedRep π t k v) :=
  determinantTwistKFinite_rep (inducedSpace_map_determinantTwist π t s)
    (fun g _ _ hf => rightTranslation_mem_inducedSpace hf g)
    (fun g _ _ hf => rightTranslation_mem_inducedSpace hf g) k v

theorem inducedDeterminantTwistKFinite_lie (π : Blocks F B) (t : Fin B.length → ℂ) (s : ℝ)
    (X : ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F) (v : inducedKFinite π t) :
    inducedLie π (t + fun _ => (s : ℂ)) X (inducedDeterminantTwistKFinite π t s v) =
      inducedDeterminantTwistKFinite π t s (inducedLie π t X v) +
        determinantTwistDifferential F N s X • inducedDeterminantTwistKFinite π t s v :=
  determinantTwistKFinite_lie (inducedSpace_map_determinantTwist π t s)
    (fun g _ _ hf => rightTranslation_mem_inducedSpace hf g)
    (fun g _ _ hf => rightTranslation_mem_inducedSpace hf g)
    (fun _ hf => hf.1) (fun _ hf => hf.1)
    (fun X _ hf => rightDerivative_mem_inducedSpace hf X)
    (fun X _ hf => rightDerivative_mem_inducedSpace hf X) X v

end Langlands.NormalizedIntertwining.Archimedean
