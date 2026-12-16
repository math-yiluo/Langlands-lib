import Langlands.Endoscopy.ECR.TwistedJacquet
import Langlands.Endoscopy.Packet.CuspidalDerivative

/-! # Divided derivatives in the coordinates of a single rank -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet
open scoped Classical
variable {U I J R : Type*} (F : Module.End ℕ (U →₀ ℕ)) (k : ℕ) (s : I ↪ U) (t : J ↪ U)

/-- The power derivative of every source label is concentrated in the
target rank and has multiplicities divisible by the factorial. -/
structure DerivativeRank : Prop where
  supported : ∀ p a, (F ^ k) (Finsupp.single (s p) 1) a ≠ 0 → ∃ j, t j = a
  integral : ∀ p a, k.factorial ∣ (F ^ k) (Finsupp.single (s p) 1) a

namespace DerivativeRank

def toComplex (v : U →₀ ℕ) : U →₀ ℂ := v.mapRange Nat.cast Nat.cast_zero

/-- The normalized power in complex coordinates of the target rank. -/
def coeff (p : I) : J →₀ ℂ :=
  (k.factorial : ℂ)⁻¹ • (Finsupp.lcomapDomain (R := ℂ) t t.injective)
    (toComplex ((F ^ k) (Finsupp.single (s p) 1)))

theorem coeff_apply (p : I) (q : J) :
    coeff F k s t p q = (k.factorial : ℂ)⁻¹ * ((F ^ k) (Finsupp.single (s p) 1) (t q) : ℂ) := by
  rw [coeff, Finsupp.smul_apply, smul_eq_mul]
  rfl

variable {F k s t} {G : Module.End ℕ (U →₀ ℕ)} {r : R ↪ U} (H : DerivativeRank F k s t)

theorem power_ne_zero {p : I} (hp : coeff F k s t p ≠ 0) :
    (F ^ k) (Finsupp.single (s p) 1) ≠ 0 := by
  intro hz
  apply hp
  ext q
  simp [coeff_apply, hz]

include H

theorem effective (p : I) (q : J) : ∃ n : ℕ, coeff F k s t p q = (n : ℂ) := by
  obtain ⟨n,hn⟩ := H.integral p (t q)
  refine ⟨n, ?_⟩
  rw [coeff_apply, hn, Nat.cast_mul, inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

theorem power_zero {p : I} (hp : coeff F k s t p = 0) : (F ^ k) (Finsupp.single (s p) 1) = 0 := by
  ext a
  change (F ^ k) (Finsupp.single (s p) 1) a = 0
  by_contra hn
  obtain ⟨q, rfl⟩ := H.supported _ _ hn
  have h := coeff_apply F k s t p q
  rw [hp, Finsupp.zero_apply] at h
  exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (Nat.cast_ne_zero.mpr hn) h.symm

theorem power_eq {p p' : I} (hp : coeff F k s t p = coeff F k s t p') :
    (F ^ k) (Finsupp.single (s p) 1) = (F ^ k) (Finsupp.single (s p') 1) := by
  ext a
  by_cases ha : ∃ j, t j = a
  · obtain ⟨j, rfl⟩ := ha
    have he := congrArg (fun v : J →₀ ℂ => v j) hp
    simp only [coeff_apply] at he
    exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) he)
  · have hz (i : I) : (F ^ k) (Finsupp.single (s i) 1) a = 0 := by
      by_contra hn
      exact ha (H.supported _ _ hn)
    rw [hz, hz]

theorem rule (K : DerivativeRank F (k+1) s r) (h : CuspidalDerivative F G) :
    HighestRule (coeff F k s t) (coeff F (k+1) s r) := by
  constructor
  · intro p hp hn
    obtain ⟨a, ha⟩ := h.highest k (s p) (K.power_zero hp) (power_ne_zero hn) (H.integral p)
    obtain ⟨q, rfl⟩ := H.supported p a (by rw [ha]; simp [Nat.factorial_ne_zero])
    refine ⟨q, ?_⟩
    ext j
    by_cases hj : q = j
    · subst j
      simp [coeff_apply, ha, Nat.factorial_ne_zero]
    · have ht : t q ≠ t j := fun e => hj (t.injective e)
      simp [coeff_apply, ha, hj, ht]
  · intro p p' hp hn he
    exact s.injective (h.unique k _ _ (K.power_zero hp) (power_ne_zero hn) (H.power_eq he)
      (H.integral p))

theorem stable {B C : Type*} [AddCommGroup B] [AddCommGroup C] {L : PairedPacket I B}
    {M : PairedPacket J C} {ε : ℂ} (K : DerivativeRank F (k+1) s r)
    (h : CuspidalDerivative F G) (hl : L.MultiplicityFree)
    (T : TwistedJacquet L M (coeff F k s t) (coeff F (k+1) s r) k ε) :
    L.StableDerivative M (coeff F k s t) ε :=
  T.stable hl (fun i => K.effective (L.label i)) (H.rule K h)

end DerivativeRank
end Langlands.Endoscopy.ECR
