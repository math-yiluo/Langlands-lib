import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransferPrincipalSeries
import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.Archimedean.RealBlockRotation

/-!
# Block Fourier coefficients along the blocks of the Levi

For `GL_N(ℝ)` and a block shape `B`, the rotation in the coordinates `a, a + 1` of block `i`
embeds as the rotation in the coordinates `start i + a, start i + a + 1` of `GL_N(ℝ)`. Hence
the block Fourier coefficients of a block restriction are, up to a factor, block Fourier
coefficients of the function on `GL_N(ℝ)`, and transfers of functions whose block targets
have vanishing Fourier coefficients have vanishing Fourier coefficients. See the paired
Markdown.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff NNReal Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

namespace LeviTensor

variable {N : ℕ} {B : BlockShape N}

/-- Positions of `GL_N` determine the block and the position in the block. -/
theorem block_eq_of_start_add_eq {i j : Fin B.length} {a : Fin (B.size i)} {b : Fin (B.size j)}
    (h : RealLeviChart.start B.size j + b = RealLeviChart.start B.size i + a) :
    j = i ∧ (b : ℕ) = a := by
  have h' : B.indexEquiv ⟨j, b⟩ = B.indexEquiv ⟨i, a⟩ :=
    Fin.ext (by rw [val_indexEquiv, val_indexEquiv]; exact h)
  have := B.indexEquiv.injective h'
  cases this
  exact ⟨rfl, rfl⟩

theorem start_add_lt {i : Fin B.length} {a : ℕ} (ha : a < B.size i) :
    RealLeviChart.start B.size i + a < N := by
  have := (B.indexEquiv ⟨i, ⟨a, ha⟩⟩).2
  rwa [val_indexEquiv] at this

/-- The rotation in the coordinates `a, a + 1` of block `i` embeds as the rotation in the
coordinates `start i + a, start i + a + 1`. -/
theorem leviEmbedding_blockSingle_blockRotation {i : Fin B.length} {a : ℕ}
    (ha : a + 1 < B.size i) (θ : ℝ) :
    B.leviEmbedding ℝ (blockSingle i (blockRotation (B.size i) a θ)) =
      blockRotation N (RealLeviChart.start B.size i + a) θ := by
  have hN : RealLeviChart.start B.size i + a + 1 < N := by
    have := start_add_lt ha
    omega
  have key₀ : ∀ (j : Fin B.length) (b : Fin (B.size j)),
      RealLeviChart.start B.size j + b = RealLeviChart.start B.size i + a →
        j = i ∧ (b : ℕ) = a := fun j b h =>
    block_eq_of_start_add_eq (a := ⟨a, by omega⟩) h
  have key₁ : ∀ (j : Fin B.length) (b : Fin (B.size j)),
      RealLeviChart.start B.size j + b = RealLeviChart.start B.size i + a + 1 →
        j = i ∧ (b : ℕ) = a + 1 := fun j b h =>
    block_eq_of_start_add_eq (a := ⟨a + 1, ha⟩) (by rw [h]; rfl)
  refine Units.ext ?_
  rw [← blockInclusionMatrix_val]
  ext x y
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨k, c⟩, rfl⟩ := B.indexEquiv.surjective y
  rw [RealBlockRotation.blockRotation_apply hN]
  simp only [blockInclusionMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, val_indexEquiv, EmbeddingLike.apply_eq_iff_eq]
  by_cases hjk : j = k
  · subst hjk
    simp only [Matrix.blockDiagonal'_apply_eq]
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, RealBlockRotation.blockRotation_apply ha, Fin.ext_iff,
        Sigma.mk.inj_iff, heq_eq_eq, true_and]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp only [Function.update_of_ne hji, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq,
        true_and]
      have h1 := fun h => hji (key₀ j b h).1
      have h2 := fun h => hji (key₁ j b h).1
      split_ifs <;> first | rfl | (exfalso; tauto)
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hjk]
    have hne : ¬ (⟨j, b⟩ : B.Index) = ⟨k, c⟩ := fun h => hjk (Sigma.mk.inj_iff.mp h).1
    have h1 : ¬ (RealLeviChart.start B.size j + b = RealLeviChart.start B.size i + a + 1 ∧
        RealLeviChart.start B.size k + c = RealLeviChart.start B.size i + a) := fun h =>
      hjk ((key₁ j b h.1).1.trans (key₀ k c h.2).1.symm)
    have h2 : ¬ (RealLeviChart.start B.size j + b = RealLeviChart.start B.size i + a ∧
        RealLeviChart.start B.size k + c = RealLeviChart.start B.size i + a + 1) := fun h =>
      hjk ((key₀ j b h.1).1.trans (key₁ k c h.2).1.symm)
    simp only [h1, h2, hne, false_and, ↓reduceIte]

/-- The `χ_s`-factor of an embedded block rotation is `1`. -/
theorem inducingCharacter_blockSingle_blockRotation (s : Fin B.length → ℂ) (i : Fin B.length)
    (a : ℕ) (θ : ℝ) :
    inducingCharacter B s (blockSingle i (blockRotation (B.size i) a θ)) = 1 :=
  inducingCharacter_eq_one s (blockSingle_mem_leviCompact (blockRotation_mem_unitaryCompact _ _ _))

/-- **Fourier coefficients of block restrictions.** The Fourier coefficient of the restriction
of `f` to block `i` along the rotations in the coordinates `a, a + 1` is, up to the factor
`χ_s(ι_i g)⁻¹`, the Fourier coefficient of `f` along the rotations in the coordinates
`start i + a, start i + a + 1`, at `ι_i g`. -/
theorem blockFourierCoefficient_blockRestriction (s : Fin B.length → ℂ) {i : Fin B.length}
    {a : ℕ} (ha : a + 1 < B.size i) (k : ℤ) (f : Langlands.GeneralLinear N ℝ → ℂ)
    (g : Langlands.GeneralLinear (B.size i) ℝ) :
    blockFourierCoefficient (B.size i) a k (blockRestriction s i f) g =
      (inducingCharacter B s (blockSingle i g))⁻¹ *
        blockFourierCoefficient N (RealLeviChart.start B.size i + a) k f
          (B.leviEmbedding ℝ (blockSingle i g)) := by
  unfold blockFourierCoefficient
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext θ
  rw [blockRestriction_apply, slice, mul_one, blockSingle_mul, inducingCharacter_mul,
    inducingCharacter_blockSingle_blockRotation, one_mul, map_mul,
    leviEmbedding_blockSingle_blockRotation ha]
  ring

/-- Vanishing Fourier coefficients pass to block restrictions. -/
theorem blockFourierCoefficient_blockRestriction_eq_zero (s : Fin B.length → ℂ)
    {i : Fin B.length} {a : ℕ} (ha : a + 1 < B.size i) {k : ℤ}
    {f : Langlands.GeneralLinear N ℝ → ℂ}
    (hf : ∀ g, blockFourierCoefficient N (RealLeviChart.start B.size i + a) k f g = 0)
    (g : Langlands.GeneralLinear (B.size i) ℝ) :
    blockFourierCoefficient (B.size i) a k (blockRestriction s i f) g = 0 := by
  rw [blockFourierCoefficient_blockRestriction s ha, hf, mul_zero]

namespace TransferData

variable {s : Fin B.length → ℂ}
  {V : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) ℝ → ℂ)}
  (D : TransferData ℝ B s V) (κ : CompactFactor ℝ N)

/-- **Fourier coefficients of transfers.** If the target spaces lie in spaces `V'_j` stable under
right translation, and the functions of `V'_i` are continuous with vanishing `k`-th Fourier
coefficient at `1` along the rotations in the coordinates `a, a + 1` of block `i`, then the
transfers have vanishing `k`-th Fourier coefficients along the rotations in the coordinates
`start i + a, start i + a + 1`. -/
theorem blockFourierCoefficient_transfer_eq_zero
    {V' : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) ℝ → ℂ)}
    (hVV' : ∀ i, V i ≤ V' i)
    (hV' : ∀ i (t : Langlands.GeneralLinear (B.size i) ℝ), ∀ v ∈ V' i, (fun x => v (x * t)) ∈ V' i)
    {i : Fin B.length} {a : ℕ} (ha : a + 1 < B.size i) {k : ℤ}
    (hcont : ∀ v ∈ V' i, Continuous v)
    (hF : ∀ v ∈ V' i, blockFourierCoefficient (B.size i) a k v 1 = 0)
    {h : Langlands.GeneralLinear N ℝ → ℂ} (hh : h ∈ D.S) (g : Langlands.GeneralLinear N ℝ) :
    blockFourierCoefficient N (RealLeviChart.start B.size i + a) k (D.transfer κ h) g = 0 := by
  set e : ℝ → ℂ := fun θ => Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) with he
  have hec : Continuous e := Complex.continuous_exp.comp (by fun_prop)
  have hint : ∀ θ, D.transfer κ h (blockRotation N (RealLeviChart.start B.size i + a) θ * g) =
      slice B s (D.transfer κ h) g (blockSingle i (blockRotation (B.size i) a θ)) := by
    intro θ
    rw [slice, inducingCharacter_blockSingle_blockRotation, inv_one, one_mul,
      leviEmbedding_blockSingle_blockRotation ha]
  unfold blockFourierCoefficient
  simp only [hint]
  refine (leviSpan_induction (U := V')
    (p := fun φ => Continuous (fun θ : ℝ => φ (blockSingle i (blockRotation (B.size i) a θ))) ∧
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        φ (blockSingle i (blockRotation (B.size i) a θ)) * e θ = 0)
    (fun w hw => ?_) ?_ (fun φ ψ h₁ h₂ => ?_) (fun c φ h₁ => ?_)
    (D.transfer_slice_mem_of κ hVV' hV' hh g)).2
  · set c := ∏ j ∈ Finset.univ.erase i, w j 1
    have hprod : ∀ r, prodFun w (blockSingle i r) = c * w i r := by
      intro r
      simp only [prodFun]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), blockSingle_same, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [blockSingle_ne (Finset.ne_of_mem_erase hj)]
    have hwc : Continuous fun θ : ℝ => w i (blockRotation (B.size i) a θ) :=
      (hcont _ (hw i)).comp (continuous_blockRotation _ _)
    refine ⟨?_, ?_⟩
    · simp only [hprod]
      exact continuous_const.mul hwc
    · simp only [hprod, mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      have := hF _ (hw i)
      unfold blockFourierCoefficient at this
      simp only [mul_one] at this
      rw [this, mul_zero]
  · exact ⟨continuous_const, by simp⟩
  · refine ⟨h₁.1.add h₂.1, ?_⟩
    simp only [Pi.add_apply, add_mul]
    rw [intervalIntegral.integral_add
      (f := fun θ => φ (blockSingle i (blockRotation (B.size i) a θ)) * e θ)
      (g := fun θ => ψ (blockSingle i (blockRotation (B.size i) a θ)) * e θ)
      ((h₁.1.mul hec).intervalIntegrable _ _) ((h₂.1.mul hec).intervalIntegrable _ _), h₁.2,
      h₂.2, add_zero]
  · refine ⟨continuous_const.mul h₁.1, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [intervalIntegral.integral_const_mul, h₁.2, mul_zero]

end TransferData

end LeviTensor

end Langlands.NormalizedIntertwining.Archimedean
