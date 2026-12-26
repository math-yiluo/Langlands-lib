import Langlands.Endoscopy.Tempered.PfaffianDirectionStatement
import Langlands.Endoscopy.Tempered.PfaffianGradientProof
import Langlands.Endoscopy.Tempered.PfaffianAdjugateProof
import Langlands.Endoscopy.Tempered.NilpotentPowersProof

/-! # Pulling the skew trace gradient back along the Gram matrix -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix
open scoped Matrix.Norms.Elementwise

theorem pfaffianDirection : PfaffianDirectionStatement := by
  intro F _ _ _ ι _ _ m e B hs hb P
  obtain ⟨H, hc, hH⟩ := pfaffianGradient (F := F) m e
  have hu := (isUnit_iff_isUnit_det B).mpr hb
  let L := (LinearMap.mulLeft F B).toContinuousLinearMap
  let Z := fun X => H (B * X) * B
  have hskew (Y : Matrix ι ι F) (hy : Yᵀ * B = -(B * Y)) : (B * Y)ᵀ = -(B * Y) := by
    rw [transpose_mul, hs, hy]
  refine ⟨Z, ?_, ?_⟩
  · exact (hc.comp L.continuous).matrix_mul continuous_const
  intro X
  obtain ⟨hd, ht, hp, hn, _, hscale⟩ := hH (B * X)
  refine ⟨⟨_, hd.comp X L.hasStrictFDerivAt, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro Y hy
    change fderiv F (pfaffianSum e) (B * X) (B * Y) = trace (H (B * X) * B * Y)
    rw [Matrix.mul_assoc]
    exact hp _ (hskew Y hy)
  · unfold Z
    rw [transpose_mul, hs, ht, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · intro c h
    unfold Z
    rw [Matrix.mul_smul, hscale c h, Matrix.smul_mul]
  · intro g h hgh hhg hB hg
    have hgb : gᵀ * B = B * h := by
      conv_rhs => rw [← hB, Matrix.mul_assoc, hgh, Matrix.mul_one]
    have he : gᵀ * (B * (g * X * h)) * g = B * X := by
      simp only [Matrix.mul_assoc, hhg, Matrix.mul_one]
      rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    have hP := (pfaffianSum_laws e (B * (g * X * h))).1 g
    rw [he, hg, one_mul] at hP
    have hZ := (hH (B * (g * X * h))).2.2.2.2.1 g hg
    rw [he] at hZ
    refine ⟨hP.symm, ?_⟩
    unfold Z
    rw [← hZ, Matrix.mul_assoc, hgb]
    simp only [Matrix.mul_assoc]
  · intro hx
    have ha := hskew X hx
    obtain ⟨h₁,h₂⟩ := pfaffianAdjugate e (B * X) (H (B * X)) _ ha ht hd.hasFDerivAt hp
    have he : Z X * X = (P X / 2) • (1 : Matrix ι ι F) := by
      unfold Z
      rw [Matrix.mul_assoc]
      exact h₁
    refine ⟨?_, ?_⟩
    · change Z X * X = X * Z X
      rw [he]
      apply hu.mul_left_cancel
      unfold Z P
      rw [← Matrix.mul_assoc B X, ← Matrix.mul_assoc, h₂, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one]
    · intro hz htop
      have hr := nilpotentPowers X (2*m) hz htop
      apply hr.2.2 m rfl (Z X) (P X / 2) _ he
      have hne := hn ha (by rw [rank_mul_eq_right_of_isUnit_det B X hb]; exact hr.1)
      intro h
      apply hne
      apply hu.mul_right_cancel
      rw [zero_mul]
      exact h

end Langlands.Endoscopy.Tempered
