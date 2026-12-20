import Langlands.Endoscopy.ECR.PairDerivative
import Langlands.Endoscopy.ECR.DerivativeRank

/-! # The derivative immediately below a vanishing full derivative -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet
open scoped Classical
variable {U I J : Type*}

/-- A decomposition by removing `l` pairs of equal Jordan blocks, leaving
multiplicity `n+1` equal to one or two. At multiplicity two, a first
Jacquet constituent is required on the smaller representation `r`. -/
structure PreviousDerivative (F : Module.End ℕ (U →₀ ℕ)) (p : U) (k : ℕ) where
  A : Module.End ℕ (U →₀ ℕ)
  L : Module.End ℕ (U →₀ ℕ)
  R : Module.End ℕ (U →₀ ℕ)
  B : Module.End ℕ (U →₀ ℕ)
  pair : PairDerivative F A L R B
  faithful : ∀ v, B v = 0 → v = 0
  l : ℕ
  n : ℕ
  size : k = n + 2*l + 1
  r : U
  induced : (A ^ l) (Finsupp.single r 1) = Finsupp.single p 1
  base : n = 0 ∨ n = 1 ∧ F (Finsupp.single r 1) ≠ 0

namespace PreviousDerivative
variable {F G : Module.End ℕ (U →₀ ℕ)} {p : U} {k : ℕ} (D : PreviousDerivative F p k)

include D in
theorem reduced (hz : (F ^ k) (Finsupp.single p 1) = 0) :
    (F ^ (D.n+1)) (Finsupp.single D.r 1) = 0 := by
  rw [D.size, ← D.induced] at hz
  generalize D.l = l at hz
  induction l with
  | zero => simpa using hz
  | succ l ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ' D.A, Module.End.mul_apply,
      show D.n+2*l+2+1 = D.n+2*l+1+2 by rfl, D.pair.zero_iff _ _ D.faithful] at hz
    exact ih hz

/-- The smaller input is undifferentiated in odd multiplicity, and is
differentiated once in even multiplicity. -/
theorem power (hz : (F ^ k) (Finsupp.single p 1) = 0) :
    (F ^ (k-1)) (Finsupp.single p 1) =
      (k-1).factorial • (D.B ^ D.l) ((F ^ D.n) (Finsupp.single D.r 1)) := by
  rw [D.size, ← D.induced] at hz
  rw [show k-1 = D.n+2*D.l by have := D.size; omega, ← D.induced]
  have he : D.n.factorial = 1 := by rcases D.base with h | ⟨h,_⟩ <;> simp [h]
  exact D.pair.iterate D.l D.faithful hz (by rw [he, one_smul])

theorem odd (hk : Odd k) (hz : (F ^ k) (Finsupp.single p 1) = 0) :
    (F ^ (k-1)) (Finsupp.single p 1) = (k-1).factorial • (D.B ^ D.l) (Finsupp.single D.r 1) := by
  have hs := D.size
  obtain ⟨m,hm⟩ := hk
  have hn : D.n = 0 := D.base.resolve_right (by rintro ⟨e,_⟩; omega)
  rw [D.power hz, hn, pow_zero, Module.End.one_apply]

theorem even (hk : Even k) (hz : (F ^ k) (Finsupp.single p 1) = 0)
    (hF : CuspidalDerivative F G) :
    ∃ q, F (Finsupp.single D.r 1) = Finsupp.single q 1 ∧
      (F ^ (k-1)) (Finsupp.single p 1) = (k-1).factorial • (D.B ^ D.l) (Finsupp.single q 1) := by
  have hs := D.size
  obtain ⟨m,hm⟩ := hk
  obtain ⟨hn,hp⟩ := D.base.resolve_left (by omega)
  have hr := D.reduced hz
  rw [hn] at hr
  obtain ⟨q,hq⟩ := hF.highest 1 D.r hr (by simpa using hp) (by simp)
  rw [pow_one,Nat.factorial_one,one_smul] at hq
  exact ⟨q,hq,by rw [D.power hz,hn,pow_one,hq]⟩

include D in
theorem nonzero (hz : (F ^ k) (Finsupp.single p 1) = 0) :
    (F ^ (k-1)) (Finsupp.single p 1) ≠ 0 := by
  have hb (v : U →₀ ℕ) (hv : v ≠ 0) (m : ℕ) : (D.B ^ m) v ≠ 0 := by
    induction m with
    | zero => simpa using hv
    | succ m ih => rw [pow_succ',Module.End.mul_apply]; exact fun h => ih (D.faithful _ h)
  have hn : (F ^ D.n) (Finsupp.single D.r 1) ≠ 0 := by
    rcases D.base with h | ⟨h,he⟩
    · simp [h]
    · simpa [h] using he
  rw [D.power hz]
  intro h
  apply hb _ hn D.l
  ext a
  have e := congrArg (fun x : U →₀ ℕ => x a) h
  simpa [Finsupp.smul_apply, smul_eq_mul, Nat.factorial_ne_zero] using e

include D in
theorem single (hz : (F ^ k) (Finsupp.single p 1) = 0)
    (hF : CuspidalDerivative F G)
    (hi : ∀ a, (k-1).factorial ∣ (F ^ (k-1)) (Finsupp.single p 1) a) :
    ∃ q, (F ^ (k-1)) (Finsupp.single p 1) = Finsupp.single q (k-1).factorial ∧
      (D.B ^ D.l) ((F ^ D.n) (Finsupp.single D.r 1)) = Finsupp.single q 1 := by
  have hk : k-1+1 = k := by have := D.size; omega
  obtain ⟨q,hq⟩ := hF.highest (k-1) p (by rw [hk]; exact hz) (D.nonzero hz) hi
  refine ⟨q,by simpa [Finsupp.smul_single] using hq,?_⟩
  rw [D.power hz] at hq
  ext a
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k-1))
  exact congrArg (fun x : U →₀ ℕ => x a) hq

end PreviousDerivative

namespace DerivativeRank

/-- Integral coordinates on the target rank, exact when the multiplicities
are divisible by the factorial. -/
def integralCoeff (F : Module.End ℕ (U →₀ ℕ)) (k : ℕ) (s : I ↪ U) (t : J ↪ U) (p : I) : J →₀ ℤ :=
  ((Finsupp.lcomapDomain (R := ℕ) t t.injective) ((F ^ k) (Finsupp.single (s p) 1))).mapRange
    (fun n => ((n / k.factorial : ℕ) : ℤ)) (by simp)

theorem divided_single {F : Module.End ℕ (U →₀ ℕ)} {k : ℕ} {s : I ↪ U} {t : J ↪ U}
    {p : I} {q : J} (h : (F ^ k) (Finsupp.single (s p) 1) = Finsupp.single (t q) k.factorial) :
    integralCoeff F k s t p = Finsupp.single q 1 ∧ coeff F k s t p = Finsupp.single q 1 := by
  constructor
  · ext j
    change (((F ^ k) (Finsupp.single (s p) 1) (t j) / k.factorial : ℕ) : ℤ) = _
    by_cases hj : q = j
    · subst j; simp [h,Nat.div_self (Nat.factorial_pos k)]
    · simp [h,hj,t.injective.ne hj]
  · ext j
    by_cases hj : q = j
    · subst j; simp [coeff_apply,h,Nat.factorial_ne_zero]
    · simp [coeff_apply,h,hj,t.injective.ne hj]

/-- Simultaneous identification of the irreducible label in both coordinate systems. -/
theorem previous {F G : Module.End ℕ (U →₀ ℕ)} {k : ℕ} {s : I ↪ U} {t : J ↪ U}
    (H : DerivativeRank F (k-1) s t) {p : I} (D : PreviousDerivative F (s p) k)
    (hz : (F ^ k) (Finsupp.single (s p) 1) = 0) (hF : CuspidalDerivative F G) :
    ∃ q, (D.B ^ D.l) ((F ^ D.n) (Finsupp.single D.r 1)) = Finsupp.single (t q) 1 ∧
      integralCoeff F (k-1) s t p = Finsupp.single q 1 ∧
      coeff F (k-1) s t p = Finsupp.single q 1 := by
  obtain ⟨a,ha,hb⟩ := D.single hz hF (H.integral p)
  obtain ⟨q,rfl⟩ := H.supported p a (by rw [ha]; simp [Nat.factorial_ne_zero])
  exact ⟨q,hb,divided_single ha⟩

end DerivativeRank
end Langlands.Endoscopy.ECR
