import Langlands.Endoscopy.CoTempered.JacquetStepA
import Langlands.Endoscopy.CoTempered.JacquetZetaProof

/-! # Comparing the gamma quotients in the first Jacquet step -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered.JacquetGamma
universe u g r i o w
variable {W : Type w} [DecidableEq W]

private theorem string_append (P : ℤ → ℕ → ℂ → ℂ) (c : ℤ) (l m : ℕ) (s : ℂ) :
    string P c (l+m) s = string P (c-m) l s * string P (c+l) m s := by
  unfold string
  rw [Finset.prod_range_add]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro j _ <;>
    apply congrArg (fun x => P x 1 s) <;> omega

private theorem string_split (P : ℤ → ℕ → ℂ → ℂ) (s : ℂ) {d t k : ℕ}
    (hd : 2 ≤ d) (ht : t = d + 2*k) :
    let a := (d : ℤ) - 1 + (k : ℤ)
    string P 0 t s = string P 0 (d-2) s * string P a (k+1) s * string P (-a) (k+1) s := by
  dsimp only
  rw [show t = k+1 + (d-2 + (k+1)) by omega, string_append,
    string_append P _ (d-2), show (0:ℤ) - ((d-2 + (k+1) : ℕ) : ℤ) = -((d : ℤ)-1+k) by omega,
    show (0:ℤ) + ((k+1 : ℕ) : ℤ) - ((k+1 : ℕ) : ℤ) = 0 by omega,
    show (0:ℤ) + ((k+1 : ℕ) : ℤ) + ((d-2 : ℕ) : ℤ) = (d : ℤ)-1+k by omega,
    mul_comm]

private theorem string_bottom (P : ℤ → ℕ → ℂ → ℂ) (s : ℂ) {d : ℕ} (hd : 2 ≤ d) :
    string P 0 d s = string P 0 (d-2) s * pair P ((d : ℤ)-1) 1 s := by
  have h (a : ℤ) : string P a 1 s = P a 1 s := by simp [string]
  simpa only [Nat.cast_zero,add_zero,h,mul_assoc,pair] using
    string_split P s (t := d) (k := 0) hd (by omega)

private theorem euler_shift (q : ℝ) (z : ℂ) (a c b : ℤ) (s : ℂ) (hr : (Real.sqrt q : ℂ) ≠ 0) :
    jacquetEuler q z (a+c) b s = jacquetEuler q z a (b+c) s := by
  unfold jacquetEuler
  dsimp only
  rw [zpow_add₀ hr, neg_add, zpow_add₀ hr, zpow_neg _ c]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]

private theorem scale_pair (R z : ℂ) (hr : R ≠ 0) (a c : ℤ) (k : ℕ) :
    (-R ^ (a+c) / z) ^ k * (-R ^ (a + -c) / z) ^ k = (-R ^ a / z) ^ (2*k) := by
  rw [← mul_pow, pow_mul, sq, zpow_add₀ hr, zpow_add₀ hr, zpow_neg _ c]
  congr 1
  rw [div_mul_div_comm,div_mul_div_comm,neg_mul_neg,neg_mul_neg,mul_mul_mul_comm,
    mul_inv_cancel₀ (zpow_ne_zero c hr),mul_one]

/-- The two opposite translates of a GL weight leave exactly the four
Euler endpoints of the quotient of unreflected zeta terms. -/
theorem raw_outer {q : ℝ} (hq : 1 < q) {z : ℂ} (hz : z ≠ 0) (a : ℤ) {d t k : ℕ}
    (hd : 2 ≤ d) (ht : t = d + 2*k) (s : ℂ) :
    let c := (d : ℤ) - 1 + (k : ℤ)
    rawZetaTerm q z (a+c) (k+1) s * rawZetaTerm q z (a + -c) (k+1) s =
      rawZetaTerm q z a t s / rawZetaTerm q z a d s := by
  intro c
  have hr : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (zero_lt_one.trans hq)).ne'
  have hn := div_ne_zero (neg_ne_zero.mpr (zpow_ne_zero a hr))
    (mul_ne_zero (mul_ne_zero hr hz) (Complex.exp_ne_zero (-s * Real.log q)))
  rw [rawZetaTerm_euler q z (a+c) (show 0 < k+1 by omega),
    rawZetaTerm_euler q z (a + -c) (show 0 < k+1 by omega),
    rawZetaTerm_euler q z a (show 0 < t by omega), rawZetaTerm_euler q z a (show 0 < d by omega)]
  simp only [Nat.add_sub_cancel,euler_shift q z a c _ s hr,euler_shift q z a (-c) _ s hr,
    show 1 - ((k+1 : ℕ) : ℤ) + c = (d : ℤ)-1 by omega,
    show ((k+1 : ℕ) : ℤ) - 1 + c = (t : ℤ)-1 by omega,
    show 1 - ((k+1 : ℕ) : ℤ) + -c = 1-(t : ℤ) by omega,
    show ((k+1 : ℕ) : ℤ) - 1 + -c = 1-(d : ℤ) by omega]
  rw [div_mul_div_comm,mul_mul_mul_comm,scale_pair _ _ hr,
    show 2*k = (t-1)-(d-1) by omega, pow_sub₀ _ hn (by omega)]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem raw_pair (hr : RawZetaStatement) {q : ℝ} (hq : 1 < q)
    {Z : Multiset ℂ} (hu : ∀ z ∈ Z, ‖z‖ = 1) (n : ℕ) {d t k : ℕ}
    (hd : 2 ≤ d) (ht : t = d + 2*k) (s : ℂ) :
    let c := (d : ℤ) - 1 + (k : ℤ)
    raw q Z n c (k+1) s * raw q Z n (-c) (k+1) s = zetaBlock q Z n t s / zetaBlock q Z n d s := by
  intro c
  unfold raw
  rw [← (hr q hq).2.2, ← (hr q hq).2.2, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Multiset.prod_map_mul, ← Multiset.prod_map_div]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro z hz
  have hn : z ≠ 0 := by
    have h := hu z hz
    intro he
    simp [he] at h
  exact raw_outer hq hn _ hd ht s

private theorem cancel_singles (B C D F G H J N : ℂ) (hB : B ≠ 0) {m : ℕ} (hm : 0 < m) :
    C * (F * B) ^ (m-1) * (F * G * H) / (D * B ^ (m-1) * (J * N)) =
      G / J * (H / N) * (C * F ^ m / D) := by
  rw [mul_pow,show F ^ m = F ^ (m-1) * F by rw [← pow_succ, Nat.sub_add_cancel hm]]
  calc
    _ = G / J * (H / N) * (C * (F ^ (m-1) * F) / D) * (B ^ (m-1) / B ^ (m-1)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by rw [div_self (pow_ne_zero _ hB), mul_one]

variable {X Y : StarCaseData.{u,g,r,i,o,w} W} {C : StarChain X.φ₀ X.p₀}

theorem Expansion.ratio (E : Expansion X Y C) (hr : RawZetaStatement)
    (hz : JacquetZetaStatement.{w}) (hi : InitialZetaStatement) :
    X.D.factors.ratio =ᶠ[𝓝[≠] 0] fun s =>
      jacquetProduct E.q E.Z X.D.b C.d C.t s * Y.D.factors.ratio s := by
  let k := (C.t - C.d)/2
  let a := (C.d : ℤ) - 1
  let c := a + (k : ℤ)
  have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem _ le_rfl C.dt rfl)
  have ht : C.t = C.d + 2*k := by have := C.dt; have := C.parity; omega
  have he := (hz hi E.q E.Z X.block C.ρ X.D.b C.d C.t E.hq E.unitary E.inverse
    E.trivial X.D.factors.b.property C.hd C.dt C.parity.symm).1
  filter_upwards [E.original,E.smaller,E.ordinary,E.regular a 1 one_pos,E.regular (-a) 1 one_pos,
    E.segment c (k+1) (by omega), E.segment (-c) (k+1) (by omega),he] with s h₁ h₂ h₃ hp hn h₄ h₅ h₆
  change num X.D.factors s / den X.D.factors s = _ * (num Y.D.factors s / den Y.D.factors s)
  have hb : pair E.P a 1 s ≠ 0 := mul_ne_zero hp hn
  rw [h₁,h₂,h₃,string_bottom E.P s C.hd, string_split E.P s C.hd ht, h₆,
    ← raw_pair hr E.hq E.unitary X.D.b C.hd ht s, ← h₄, ← h₅]
  exact cancel_singles _ _ _ _ _ _ _ _ hb hm

end Langlands.Endoscopy.CoTempered.JacquetGamma
