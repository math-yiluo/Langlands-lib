import Langlands.Representation.Archimedean.RealInductionStagesSlice
import Langlands.Representation.Geometric.FlattenedLevi
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Langlands.Representation.NormalizedIntertwining.RefinementInversions
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation

/-!
# Inducing characters in stages

The normalized character on a refined parabolic is the product of the
outer normalized character and the inner normalized characters.
-/

noncomputable section

open scoped NNReal ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ}

/-- Refining the blocks adds the half exponent of the outer block to that of
the corresponding inner block. -/
theorem blockHalfExponent_flatten (B : BlockShape N) (S : BlockRefinement B)
    (i : Fin B.length) (j : Fin (S i).length) :
    blockHalfExponent (B.flatten S).size (B.flattenBlockEquiv S ⟨i, j⟩) =
      blockHalfExponent B.size i + blockHalfExponent (S i).size j := by
  let c : Fin ((S i).size j) := ⟨0, (S i).positive j⟩
  have h := congrArg Fin.val (B.index_index_eq_flatten S ⟨i, j⟩ c)
  have hstart : RealLeviChart.start (B.flatten S).size (B.flattenBlockEquiv S ⟨i, j⟩) =
      RealLeviChart.start B.size i + RealLeviChart.start (S i).size j := by
    simpa only [index_val, Fin.val_cast, c, Nat.add_zero] using h.symm
  rw [blockHalfExponent_eq_rank, blockHalfExponent_eq_rank, blockHalfExponent_eq_rank,
    hstart, B.flatten_size_flattenBlockEquiv]
  simp only [BlockShape.sum_eq]
  push_cast
  ring

variable {F : Type} [RCLike F]

private theorem detCharacter_add {n : ℕ} (a b : ℂ) (g : GeneralLinear n F) :
    detCharacter F n (a + b) g = detCharacter F n a g * detCharacter F n b g := by
  unfold detCharacter
  exact Complex.cpow_add _ _ (by
    exact_mod_cast (Units.ne_zero (normalizedDeterminantAbs F n g)))

private theorem detCharacter_levi (B : BlockShape N) (a : ℂ) (m : B.Levi F) :
    detCharacter F N a (B.leviEmbedding F m) = ∏ i, detCharacter F (B.size i) a (m i) := by
  have hAbs : normalizedDeterminantAbs F N (B.leviEmbedding F m) =
      ∏ i, normalizedDeterminantAbs F (B.size i) (m i) := by
    unfold normalizedDeterminantAbs
    rw [MonoidHom.comp_apply, Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding,
      map_prod]
    rfl
  simp only [detCharacter, hAbs, Units.coe_prod, NNReal.coe_prod]
  exact InductionStages.cpow_prod_ofReal _ _ (fun _ => NNReal.coe_nonneg _) _

/-- The product formula for the normalized inducing character of a
contiguous block refinement. -/
def RefinedInducingCharacterStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (B : BlockShape N) (S : BlockRefinement B)
    (s : Fin B.length → ℂ) (v : ∀ i, Fin (S i).length → ℝ) (m : ∀ i, (S i).Levi F),
    inducingCharacter (B.flatten S) (refinedParameter B S v s)
        ((flattenedLeviProductEquiv F B S).symm m) =
      inducingCharacter B s (fun i => (S i).leviEmbedding F (m i)) *
        ∏ i, inducingCharacter (S i) (fun j => (v i j : ℂ)) (m i)

theorem refinedInducingCharacter : RefinedInducingCharacterStatement := by
  intro F _ N B S s v m
  simp only [inducingCharacter_eq_prodFun, prodFun]
  rw [← Equiv.prod_comp (B.flattenBlockEquiv S), Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [detCharacter_levi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  let e := B.flattenBlockEquiv S
  have hhalf := blockHalfExponent_flatten B S i j
  have hsum : (s i + (v i j : ℂ)) +
      (blockHalfExponent (B.flatten S).size (e ⟨i, j⟩) : ℂ) =
      (s i + (blockHalfExponent B.size i : ℂ)) +
        ((v i j : ℂ) + (blockHalfExponent (S i).size j : ℂ)) := by
    rw [hhalf, Complex.ofReal_add]
    ring
  simp only [refinedParameter, flattenedLeviProductEquiv_symm_apply, Equiv.symm_apply_apply]
  let q := e.symm (e ⟨i, j⟩)
  change detCharacter F ((S q.1).size q.2)
    (s i + (v q.1 q.2 : ℂ) + (blockHalfExponent (B.flatten S).size (e ⟨i, j⟩) : ℂ))
    (m q.1 q.2) = _
  have hq : q = ⟨i, j⟩ := e.symm_apply_apply _
  generalize q = q' at hq ⊢
  subst q'
  rw [hsum, detCharacter_add]

end Langlands.NormalizedIntertwining.Archimedean
