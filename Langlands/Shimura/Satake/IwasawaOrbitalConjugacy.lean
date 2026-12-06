import Langlands.Shimura.Satake.IwasawaOrbitalConjugacyStatement

/-! # Conjugation of discrete orbital supports -/

set_option autoImplicit false

namespace Langlands.Shimura.SatakeAlgebra

open Langlands.Shimura.LevelHecke

variable {G : Type*} [Group G] {K B : Subgroup G}
variable {Λ : Type*} [AddCommGroup Λ] {Ω : Type*} [CommRing Ω]

theorem orbitalValue_mk (a : LevelHeckeAlgebra Ω K) (d g : G) :
    orbitalValue a d (g : G ⧸ K) = heckeFun a ((g⁻¹ * d * g : G) : G ⧸ K) := by
  let r := Quotient.out (g : G ⧸ K)
  let k := r⁻¹ * g
  have hk : k ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' (g : G ⧸ K))
  have he : g⁻¹ * d * g = k⁻¹ * (r⁻¹ * d * r) * k := by dsimp [k]; group
  have hr : ((k⁻¹ * (r⁻¹ * d * r) * k : G) : G ⧸ K) =
      k⁻¹ • ((r⁻¹ * d * r : G) : G ⧸ K) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    rw [show (k⁻¹ * (r⁻¹ * d * r) * k)⁻¹ * (k⁻¹ * (r⁻¹ * d * r)) = k⁻¹ by group]
    exact K.inv_mem hk
  unfold orbitalValue
  change heckeFun a ((r⁻¹ * d * r : G) : G ⧸ K) = _
  rw [he, hr, heckeFun_smul a (K.inv_mem hk)]

theorem orbitalValue_conj (a : LevelHeckeAlgebra Ω K) (d w : G) (q : G ⧸ K) :
    orbitalValue a (w * d * w⁻¹) (w • q) = orbitalValue a d q := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, orbitalValue_mk, orbitalValue_mk,
      show (w * g)⁻¹ * (w * d * w⁻¹) * (w * g) = g⁻¹ * d * g by group]

/-- Translate by the inverse of the cocharacter representative of the valuation. -/
private def neutralize (ν : IwasawaValuation K B Λ) (t : Multiplicative Λ →* G)
    (q : G ⧸ K) : G ⧸ K :=
  t (Multiplicative.ofAdd (-ν.coset q)) • q

theorem iwasawaOrbitalConjugacy (ν : IwasawaValuation K B Λ) (Ω : Type*) [CommRing Ω] :
    IwasawaOrbitalConjugacyStatement ν Ω := by
  intro t htB htVal w perm hw d hd a
  let N := neutralize ν t
  have hNzero (q : G ⧸ K) : ν.coset (N q) = 0 := by
    simp only [N, neutralize, ν.coset_smul _ (htB _), htVal, neg_add_cancel]
  have hNfix (q : G ⧸ K) (hq : ν.coset q = 0) : N q = q := by
    simp [N, neutralize, hq]
  have hNtranslate (l : Λ) (q : G ⧸ K) :
      N (t (Multiplicative.ofAdd l) • q) = N q := by
    simp only [N, neutralize, ν.coset_smul _ (htB _), htVal, ← mul_smul, ← map_mul]
    change t (Multiplicative.ofAdd (-(l + ν.coset q) + l)) • q = _
    rw [show -(l + ν.coset q) + l = -ν.coset q by abel]
  have hwInv (l : Λ) : w⁻¹ * t (Multiplicative.ofAdd l) =
      t (Multiplicative.ofAdd (perm.symm l)) * w⁻¹ := by
    have h := hw (perm.symm l)
    rw [perm.apply_symm_apply] at h
    calc
      w⁻¹ * t (Multiplicative.ofAdd l) =
          w⁻¹ * (t (Multiplicative.ofAdd l) * w) * w⁻¹ := by group
      _ = t (Multiplicative.ofAdd (perm.symm l)) * w⁻¹ := by rw [← h]; group
  have hNnormalizer (v : G) (f : Λ → Λ)
      (hv : ∀ l, v * t (Multiplicative.ofAdd l) = t (Multiplicative.ofAdd (f l)) * v)
      (q : G ⧸ K) : N (v • N q) = N (v • q) := by
    change N (v • (t (Multiplicative.ofAdd (-ν.coset q)) • q)) = _
    rw [← mul_smul, hv, mul_smul, hNtranslate]
  have hNvalue (z : G) (hz : ∀ l, Commute (t (Multiplicative.ofAdd l)) z)
      (q : G ⧸ K) : orbitalValue a z (N q) = orbitalValue a z q := by
    dsimp only [N, neutralize]
    let b := t (Multiplicative.ofAdd (-ν.coset q))
    have he : b * z * b⁻¹ = z := (hz _).mul_inv_cancel
    simpa only [he] using orbitalValue_conj a z b q
  let d' := w * d * w⁻¹
  have hd' (l : Λ) : Commute (t (Multiplicative.ofAdd l)) d' := by
    have h := hwInv l
    have he : t (Multiplicative.ofAdd l) * w = w * t (Multiplicative.ofAdd (perm.symm l)) := by
      calc
        _ = w * (w⁻¹ * t (Multiplicative.ofAdd l)) * w := by group
        _ = _ := by rw [h]; group
    change t (Multiplicative.ofAdd l) * d' = d' * t (Multiplicative.ofAdd l)
    calc
      t (Multiplicative.ofAdd l) * d' =
          (t (Multiplicative.ofAdd l) * w) * d * w⁻¹ := by dsimp [d']; group
      _ = w * d * t (Multiplicative.ofAdd (perm.symm l)) * w⁻¹ := by
        rw [he, mul_assoc w, (hd _).eq]
        group
      _ = w * d * (t (Multiplicative.ofAdd (perm.symm l)) * w⁻¹) := by group
      _ = d' * t (Multiplicative.ofAdd l) := by rw [← h]; dsimp [d']; group
  refine ⟨{
    toFun := fun q => ⟨N (w • q.1), hNzero _, ?_⟩
    invFun := fun q => ⟨N (w⁻¹ • q.1), hNzero _, ?_⟩
    left_inv := fun q => Subtype.ext ?_
    right_inv := fun q => Subtype.ext ?_ }⟩
  · rw [hNvalue d' hd', orbitalValue_conj a d w]
    exact q.2.2
  · rw [hNvalue d hd]
    have h := orbitalValue_conj a d' w⁻¹ q.1
    have he : w⁻¹ * d' * (w⁻¹)⁻¹ = d := by dsimp [d']; group
    rw [he] at h
    rw [h]
    exact q.2.2
  · change N (w⁻¹ • N (w • q.1)) = q.1
    rw [hNnormalizer _ _ hwInv, inv_smul_smul, hNfix _ q.2.1]
  · change N (w • N (w⁻¹ • q.1)) = q.1
    rw [hNnormalizer _ _ hw, smul_inv_smul, hNfix _ q.2.1]

end Langlands.Shimura.SatakeAlgebra
