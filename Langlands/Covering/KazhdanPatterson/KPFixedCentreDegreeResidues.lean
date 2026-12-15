import Langlands.Covering.KazhdanPatterson.KPTameTorusDegree
import Langlands.Covering.KazhdanPatterson.KPCharacterLift

/-! # Residues of the KP lattice with arbitrary centre degree -/

noncomputable section

namespace Langlands.KazhdanPatterson

open private dvd_sum_sub_const from Langlands.Covering.KazhdanPatterson.KPWhittakerTameTorusQuotient
open private dvd_mul_iff_div_gcd_dvd from Langlands.Covering.KazhdanPatterson.KPTameTorusOrthogonality

variable {r n : ℕ} [NeZero n] {c : ℤ}

theorem kpCenterDegree_dvd (r n : ℕ) (c : ℤ) : kpCenterDegree r n c ∣ n :=
  Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)

theorem mem_kpWhittakerLattice_iff_residues (x : Fin (r + 1) → ℤ) :
    x ∈ kpWhittakerLattice (r + 1) n c ↔
      (↑(n / kpCenterDegree (r + 1) n c) : ℤ) ∣ x 0 ∧
      ∀ i : Fin r, (n : ℤ) ∣ x i.succ - x 0 := by
  unfold kpCenterDegree
  rw [← dvd_mul_iff_div_gcd_dvd n (NeZero.pos n)]
  constructor
  · intro hx
    have hd : ∀ i, (n : ℤ) ∣ x i - x 0 := by
      intro i
      simpa only [sub_sub_sub_cancel_right] using dvd_sub (hx i) (hx 0)
    refine ⟨?_, fun i => hd i.succ⟩
    have hs := dvd_sum_sub_const x (x 0) hd
    convert dvd_sub (dvd_mul_of_dvd_right hs (-(2 * c + 1))) (hx 0) using 1
    ring
  · rintro ⟨h, hd⟩ i
    have ha : ∀ j, (n : ℤ) ∣ x j - x 0 := Fin.cases (by simp) hd
    have hs := dvd_sum_sub_const x (x 0) ha
    convert dvd_sub (dvd_sub (ha i) (dvd_mul_of_dvd_right hs (2 * c + 1))) h using 1
    ring

/-- The first coordinate modulo the scalar exponent and the differences modulo `n`. -/
def kpWhittakerResiduesEquiv {r n : ℕ} [NeZero n] (c : ℤ) :
    KPWhittakerLatticeQuotient (r + 1) n c ≃
      ZMod (n / kpCenterDegree (r + 1) n c) × (Fin r → ZMod n) := by
  let f : (Fin (r + 1) → ℤ) → ZMod (n / kpCenterDegree (r + 1) n c) × (Fin r → ZMod n) :=
    fun x => (x 0, fun i => ↑(x i.succ - x 0))
  have hf (x y : Fin (r + 1) → ℤ) :
      kpWhittakerLatticeClass (r + 1) n c x = kpWhittakerLatticeClass (r + 1) n c y ↔
        f x = f y := by
    rw [kpWhittakerLatticeClass_eq_iff, mem_kpWhittakerLattice_iff_residues]
    simp only [f, Prod.mk.injEq, funext_iff, ZMod.intCast_eq_intCast_iff_dvd_sub, Pi.sub_apply]
    exact and_congr_right fun _ => forall_congr' fun i => by rw [sub_sub_sub_comm]
  refine Equiv.ofBijective (Quotient.lift f (fun x y h => (hf x y).mp (Quotient.sound h))) ⟨?_, ?_⟩
  · intro a b
    obtain ⟨x, rfl⟩ := kpWhittakerLatticeClass_surjective a
    obtain ⟨y, rfl⟩ := kpWhittakerLatticeClass_surjective b
    exact (hf x y).mpr
  · rintro ⟨a, b⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    choose l hl using fun i => ZMod.intCast_surjective (b i)
    let x : Fin (r + 1) → ℤ := Fin.cons k fun i => l i + k
    refine ⟨kpWhittakerLatticeClass (r + 1) n c x, Prod.ext rfl ?_⟩
    change (fun i : Fin r => (↑(x i.succ - x 0) : ZMod n)) = b
    funext i
    simp [x, hl]

theorem card_kpWhittakerLatticeQuotient_mul_centerDegree :
    Nat.card (KPWhittakerLatticeQuotient (r + 1) n c) * kpCenterDegree (r + 1) n c =
      n ^ (r + 1) := by
  have hd := kpCenterDegree_dvd (r + 1) n c
  have : NeZero (n / kpCenterDegree (r + 1) n c) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos n))).ne'⟩
  rw [Nat.card_congr (kpWhittakerResiduesEquiv c)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fun,
    Fintype.card_fin, pow_succ]
  rw [mul_comm _ (n ^ r), mul_assoc, Nat.div_mul_cancel hd]

end Langlands.KazhdanPatterson
