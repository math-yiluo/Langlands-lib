import Langlands.Endoscopy.ECR.SymmetricBlocks
import Langlands.Endoscopy.ECR.MiddleExtension

/-! # The pinned action on the two outer blocks and the middle block -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear BaseChange Shimura.KottwitzDual TwistedExtension
universe u v w
variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) {n k : ℕ}

theorem twist_entry (g : GeneralLinear n E) (i j : Fin n) :
    glTwist σ n hσ g i j = (-1 : E) ^ i.val * σ (g⁻¹ j.rev i.rev) * (-1 : E) ^ j.val := by
  rw [glTwist_apply]
  change (signedAntidiagonal n E * (inverseTranspose n E (entrywiseAut σ n g)).val *
    (signedAntidiagonal n E).transpose) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · simp only [Matrix.transpose_apply, signedAntidiagonal, ↓reduceIte,
        inverseTranspose_entry, ← map_inv, entrywiseAut_apply_apply]
    · intro a _ ha
      simp [signedAntidiagonal, ha]
    · simp
  · intro a _ ha
    simp [signedAntidiagonal, ha]
  · simp

/-- On a diagonal block the two offset signs cancel. -/
private theorem diagonal (B : BlockShape n) (x y : B.Levi E)
    (hy : B.leviEmbedding E y = glTwist σ n hσ (B.leviEmbedding E x))
    (a b : ℕ) (h : a + k + b = n) (ι κ : Fin k ↪ Fin n)
    (hι : ∀ i, (ι i).val = a + i.val) (hκ : ∀ i, (κ i).val = b + i.val)
    (u v : GeneralLinear k E)
    (hu : ∀ i j, B.leviEmbedding E y (ι i) (ι j) = u i j)
    (hv : ∀ i j, B.leviEmbedding E (x⁻¹) (κ i) (κ j) = v⁻¹ i j) :
    u = glTwist σ k hσ v := by
  have hr (i : Fin k) : (ι i).rev = κ i.rev := by
    apply Fin.ext
    rw [hκ, Fin.val_rev, hι, Fin.val_rev]
    omega
  ext i j
  rw [← hu, hy, twist_entry, hr, hr, ← map_inv, hv, hι, hι, pow_add, pow_add, twist_entry]
  have hs : (-1 : E) ^ a * (-1) ^ a = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    _ = ((-1 : E) ^ a * (-1) ^ a) * ((-1) ^ i.val * σ (v⁻¹ j.rev i.rev) * (-1) ^ j.val) := by ring
    _ = _ := by rw [hs, one_mul]

variable {d : ℕ} (hd : 0 < d)

/-- The two outer coordinates are exchanged and all three undergo their pinned twists. -/
def productTwist (d m : ℕ) : MulAut (Product d m E) :=
  MulEquiv.prodCongr (exchange (glTwist σ d hσ)) (glTwist σ m hσ)

theorem productTwist_involutive (d m : ℕ) : Function.Involutive (productTwist σ hσ d m) := by
  intro x
  exact Prod.ext (exchange_involutive _ x.1) (glTwist_glTwist σ m hσ x.2)

theorem continuous_productTwist [TopologicalSpace E] [IsTopologicalRing E]
    (hc : Continuous σ) (d m : ℕ) : Continuous (productTwist σ hσ d m) := by
  have h := continuous_glTwist σ d hσ hc
  exact ((h.comp (continuous_snd.comp continuous_fst)).prodMk
    (h.comp (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_glTwist σ m hσ hc).comp continuous_snd)

private theorem first (m : ℕ) (i : Fin d) :
    ((blocks hd (m+1)).index 0 i).val = 0 + i.val := by
  simp only [BlockShape.index, BlockShape.indexEquiv, Function.Embedding.coeFn_mk, Equiv.trans_apply,
    finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp

private theorem mid (m : ℕ) (i : Fin (m+1)) :
    ((blocks hd (m+1)).index 1 i).val = d + i.val := by
  simp only [BlockShape.index, BlockShape.indexEquiv, Function.Embedding.coeFn_mk, Equiv.trans_apply,
    finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  change (∑ j : Fin 1, ![d,m+1,d] (Fin.castLE (by decide : 1 ≤ 3) j)) + i.val = d + i.val
  rw [Fin.sum_univ_one]
  rfl

private theorem last (m : ℕ) (i : Fin d) :
    ((blocks hd (m+1)).index 2 i).val = d + (m+1) + i.val := by
  simp only [BlockShape.index, BlockShape.indexEquiv, Function.Embedding.coeFn_mk, Equiv.trans_apply,
    finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  change (∑ j : Fin 2, ![d,m+1,d] (Fin.castLE (by decide : 2 ≤ 3) j)) + i.val =
    d + (m+1) + i.val
  rw [Fin.sum_univ_two]
  rfl

/-- Read the restriction of the ambient automorphism in product coordinates. -/
theorem in_coordinates (m : ℕ) (x y : (blocks hd m).Levi E)
    (hy : (blocks hd m).leviEmbedding E y = glTwist σ (d+m+d) hσ ((blocks hd m).leviEmbedding E x)) :
    coordinates hd E m y = productTwist σ hσ d m (coordinates hd E m x) := by
  cases m with
  | zero =>
    let B := blocks hd 0
    have h₀ (i : Fin d) : (B.index 0 i).val = 0 + i.val := by
      rw [Shahidi.twoBlocks_index_first hd hd, Fin.val_castAdd, zero_add]
    have h₁ (i : Fin d) : (B.index 1 i).val = d + i.val := by
      rw [Shahidi.twoBlocks_index_second hd hd, Fin.val_natAdd]
    refine Prod.ext (Prod.ext ?_ ?_) (map_one (glTwist σ 0 hσ)).symm
    · exact diagonal σ hσ B x y hy 0 d (by omega) _ _ h₀ h₁ (y 0) (x 1)
        (B.leviEmbedding_apply_same E y 0) (B.leviEmbedding_apply_same E x⁻¹ 1)
    · exact diagonal σ hσ B x y hy d 0 (by omega) _ _ h₁ h₀ (y 1) (x 0)
        (B.leviEmbedding_apply_same E y 1) (B.leviEmbedding_apply_same E x⁻¹ 0)
  | succ m =>
    let B := blocks hd (m+1)
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact diagonal σ hσ B x y hy 0 (d+(m+1)) (by omega) _ _ (first hd m) (last hd m) (y 0) (x 2)
        (B.leviEmbedding_apply_same E y 0) (B.leviEmbedding_apply_same E x⁻¹ 2)
    · exact diagonal σ hσ B x y hy (d+(m+1)) 0 (by omega) _ _ (last hd m) (first hd m) (y 2) (x 0)
        (B.leviEmbedding_apply_same E y 2) (B.leviEmbedding_apply_same E x⁻¹ 0)
    · exact diagonal σ hσ B x y hy d d rfl _ _ (mid hd m) (mid hd m) (y 1) (x 1)
        (B.leviEmbedding_apply_same E y 1) (B.leviEmbedding_apply_same E x⁻¹ 1)

end Langlands.Endoscopy.ECR.SymmetricBlocks
