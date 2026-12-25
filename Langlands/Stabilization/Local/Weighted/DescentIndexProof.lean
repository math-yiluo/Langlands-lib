import Langlands.Stabilization.Local.Weighted.DescentIndexStatement
import Langlands.Stabilization.Local.Weighted.EndoscopicIndexProof
import Langlands.Stabilization.Local.Weighted.DescentGeometryProof

/-! # Relative indices in the square of fixed centers -/

namespace Langlands.Stabilization.Local.Weighted

universe u v

namespace DescentCenters

variable {T : Type*} [CommGroup T] (C : DescentCenters T)

/-- The projection `p₂ : M/G → R/L` of MW II.1.14(4) is surjective, since `M L = R`. -/
theorem projection_surjective : Function.Surjective C.projection := by
  apply centerQuotientMap_surjective
  rw [inf_of_le_left (show C.M ≤ C.R from le_sup_left.trans C.coverR.le), C.coverR]

/-- The kernel of `p₂` has order `[M ⊓ L : G]`. -/
theorem projection_card : Nat.card C.projection.ker = C.G.relIndex (C.M ⊓ C.L) := by
  rw [projection, centerQuotientMap_kernel, inf_of_le_left C.hGL,
    inf_of_le_left (show C.M ≤ C.R from le_sup_left.trans C.coverR.le)]

/-- For `X ≤ A ≤ Y`, the tower `X ≤ B ⊓ A ≤ B ⊓ Y`, with the second index
computed by the modular law `(B ⊔ A) ⊓ Y = A ⊔ (B ⊓ Y)`. -/
private theorem index_tower {X A B Y : Subgroup T} (hXA : X ≤ A) (hAY : A ≤ Y) :
    X.relIndex (B ⊓ A) * A.relIndex ((B ⊔ A) ⊓ Y) = X.relIndex (B ⊓ Y) := by
  rw [sup_comm B, sup_inf_assoc_of_le B hAY, Subgroup.relIndex_sup_left]
  have h := Subgroup.relIndex_inf_mul_relIndex X A (B ⊓ Y)
  rw [inf_left_comm A, inf_of_le_left hAY, inf_of_le_left hXA] at h
  exact h

/-- The integral form `k m l = r g e₀` of MW II.1.14(4)–(6), where
`e₀ = [M' ⊓ L' : G']`. -/
theorem cross_product :
    Nat.card C.projection.ker * centerIndex C.M C.M' * centerIndex C.L C.L' =
      centerIndex C.R C.R' * centerIndex C.G C.G' * C.G'.relIndex (C.M' ⊓ C.L') := by
  have hMR : C.M ≤ C.M' := le_sup_left.trans C.coverM.le
  have hLR : C.L ≤ C.R := le_sup_right.trans C.coverR.le
  have hG'M' : C.G' ≤ C.M' := le_sup_right.trans C.coverM.le
  have hcover : C.M ⊔ (C.M' ⊓ C.L') = C.M' := by
    refine le_antisymm (sup_le hMR inf_le_left) ?_
    exact C.coverM.ge.trans (sup_le_sup_left (le_inf hG'M' C.hG'L') _)
  have ha := index_tower (B := C.M) C.hGL C.hLL'
  rw [C.coverR] at ha
  have hb := Subgroup.relIndex_inf_mul_relIndex C.G C.M (C.M' ⊓ C.L')
  rw [← inf_assoc, inf_of_le_left hMR, inf_of_le_left C.hGM,
    ← Subgroup.relIndex_sup_left (C.M' ⊓ C.L') C.M, hcover] at hb
  have hc := Subgroup.relIndex_inf_mul_relIndex C.L C.R C.L'
  rw [inf_of_le_left hLR, ← Subgroup.relIndex_sup_left C.L' C.R, C.coverR'] at hc
  rw [projection_card, centerIndex, centerIndex, centerIndex, centerIndex, ← hc,
    mul_assoc (C.R.relIndex C.R'), Subgroup.relIndex_mul_relIndex _ _ _ C.hGG'
      (le_inf hG'M' C.hG'L'), ← hb, ← ha]
  ac_rfl

end DescentCenters

/-- Dividing `k m l = r g e₀` by `l g e₀` in `ℂ` gives `k ((m / g) / e₀) = r / l`. -/
private theorem divide_cross {k m l r g e : ℕ} (h : k * m * l = r * g * e)
    (hk : k ≠ 0) (hm : m ≠ 0) (hl : l ≠ 0) :
    (k : ℂ) * (endoscopicFactor True m g / (e : ℂ)) = endoscopicFactor True r l := by
  have hn : r * g * e ≠ 0 := h ▸ mul_ne_zero (mul_ne_zero hk hm) hl
  have hg : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have he : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul hn)
  have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  simp only [endoscopicFactor, ite_eq_left trivial]
  rw [div_div, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero hg he) hl',
    ← mul_assoc (r : ℂ)]
  exact_mod_cast h

/-- Proof of `DescentIndexLaws`. -/
theorem descentIndexLaws : DescentIndexLaws.{u, v} := by
  intro T _ C k m g l r e
  refine ⟨C.projection_surjective, C.projection_card, C.cross_product, ?_⟩
  intro hk hm hl
  have hw := divide_cross C.cross_product hk hm hl
  refine ⟨hw, ?_⟩
  intro A _ _ _ G R M L hGM hMR hGL hLR
  have heq := (descentGeometryLaws A G R M L hGM hMR hGL hLR).2.2.2 T C.G' C.M' C.L'
  rw [heq, Complex.ofReal_div, Complex.ofReal_natCast]
  change (k : ℂ) * (endoscopicFactor True m g * ((descentD G R M L : ℂ) / e)) = _
  change (k : ℂ) * (endoscopicFactor True m g / e) = endoscopicFactor True r l at hw
  rw [← hw, div_eq_mul_inv, div_eq_mul_inv]
  ac_rfl

end Langlands.Stabilization.Local.Weighted
