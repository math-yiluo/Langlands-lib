import Langlands.Endoscopy.CoTempered.MixedGamma

/-! # The gamma factors in the last inductive case of (⋆): proof

Proof of `MixedGammaStatement`. The two numerators, the change of the ordinary
parameter and the mixed cross ratio are expanded through one family of Deligne
segments. The strings at the bottom and the top of the chain are split into the
strings that remain and the two outer strings, and the outer strings are evaluated by
the zeta quotient of `JacquetZetaStatement`.
-/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure JacquetBlocks JacquetGamma

universe u g r i o w

namespace MixedGammaProof

private theorem rawZetaTerm_euler (q : ℝ) (z : ℂ) (a : ℤ) {d : ℕ} (hd : 0 < d) (s : ℂ) :
    rawZetaTerm q z a d s =
      (-(Real.sqrt q : ℂ) ^ a / (Real.sqrt q * z * Complex.exp (-s * Real.log q))) ^ (d-1) *
      jacquetEuler q z a (1 - (d : ℤ)) s / jacquetEuler q z a ((d : ℤ) - 1) s := by
  let R := (Real.sqrt q : ℂ)
  have hpow : R ^ ((d : ℤ) - 1) = R ^ (d - 1) := by
    rw [← Int.natCast_one, ← Int.natCast_sub hd, zpow_natCast]
  unfold rawZetaTerm jacquetEuler
  dsimp only
  rw [neg_sub, zpow_neg, hpow]
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, R]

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
  simpa only [Nat.cast_zero, add_zero, h, mul_assoc, pair] using
    string_split P s (t := d) (k := 0) hd (by omega)

private theorem euler_shift (q : ℝ) (z : ℂ) (a c b : ℤ) (s : ℂ) (hr : (Real.sqrt q : ℂ) ≠ 0) :
    jacquetEuler q z (a+c) b s = jacquetEuler q z a (b+c) s := by
  unfold jacquetEuler
  dsimp only
  rw [zpow_add₀ hr, neg_add, zpow_add₀ hr, zpow_neg _ c]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

private theorem scale_pair (R z : ℂ) (hr : R ≠ 0) (a c : ℤ) (k : ℕ) :
    (-R ^ (a+c) / z) ^ k * (-R ^ (a + -c) / z) ^ k = (-R ^ a / z) ^ (2*k) := by
  rw [← mul_pow, pow_mul, sq, zpow_add₀ hr, zpow_add₀ hr, zpow_neg _ c]
  congr 1
  rw [div_mul_div_comm, div_mul_div_comm, neg_mul_neg, neg_mul_neg, mul_mul_mul_comm,
    mul_inv_cancel₀ (zpow_ne_zero c hr), mul_one]

/-- The two opposite translates of a GL weight leave the four Euler endpoints of the
quotient of unreflected zeta terms. -/
private theorem raw_outer {q : ℝ} (hq : 1 < q) {z : ℂ} (hz : z ≠ 0) (a : ℤ) {d t k : ℕ}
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
  simp only [Nat.add_sub_cancel, euler_shift q z a c _ s hr, euler_shift q z a (-c) _ s hr,
    show 1 - ((k+1 : ℕ) : ℤ) + c = (d : ℤ)-1 by omega,
    show ((k+1 : ℕ) : ℤ) - 1 + c = (t : ℤ)-1 by omega,
    show 1 - ((k+1 : ℕ) : ℤ) + -c = 1-(t : ℤ) by omega,
    show ((k+1 : ℕ) : ℤ) - 1 + -c = 1-(d : ℤ) by omega]
  rw [div_mul_div_comm, mul_mul_mul_comm, scale_pair _ _ hr,
    show 2*k = (t-1)-(d-1) by omega, pow_sub₀ _ hn (by omega)]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The outer strings at opposite centers give the zeta quotient of §7.4. -/
private theorem raw_pair (hr : RawZetaStatement) {q : ℝ} (hq : 1 < q)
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

/-- The scalar bookkeeping of case (c): `m - 1` bottom strings against `m - 2`, and the
mixed segments cancelling against the cross ratio. -/
private theorem cancel_mixed (U F B G H J N M D : ℂ) (hB : B ≠ 0) (hM : M ≠ 0) {m : ℕ}
    (hm : 1 < m) :
    U * (F * B) ^ (m-1) * (F * G * H) / (D * B ^ (m-2) * (J * N)) =
      G / J * (H / N) * (U * F ^ (m-2) * M / D) * (F * (F * B) / M) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  calc _ = G / J * (H / N) * (U * F ^ n * F * F * B / D) * (B ^ n / B ^ n) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    _ = G / J * (H / N) * (U * F ^ n * F * F * B / D) * (M / M) := by
          rw [div_self (pow_ne_zero _ hB), div_self hM]
    _ = _ := by
          simp only [div_eq_mul_inv]
          ring

end MixedGammaProof

open MixedGammaProof in
theorem mixedGamma : MixedGammaStatement.{u,g,r,i,o,w} := by
  intro hi hr hz W _ X C D' hC H
  let k := (C.t - C.d)/2
  let a := (C.d : ℤ) - 1
  let c := a + (k : ℤ)
  have hm : 1 < C.m := hC.2.2.1
  have ht : C.t = C.d + 2*k := by have := C.dt; have := C.parity; omega
  have he := (hz hi H.q H.Z X.block C.ρ X.D.b C.d C.t H.hq H.unitary H.inverse
    H.trivial X.D.factors.b.property C.hd C.dt C.parity.symm).1
  have hM : ∀ᶠ s in 𝓝[≠] (0 : ℂ), MixedGamma.segments H.P 0 (C.d - 1) 2 s ≠ 0 := by
    have hall : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i ∈ Finset.range (C.d - 1),
        H.P (0 + 2 * (i : ℤ) + 1 - ((C.d - 1 : ℕ) : ℤ)) 2 s ≠ 0 :=
      (Filter.eventually_all_finset _).2 fun i _ => H.regular _ 2 two_pos
    filter_upwards [hall] with s hs
    exact Finset.prod_ne_zero_iff.2 hs
  filter_upwards [H.original, H.smaller, H.ordinary, H.cross, H.regular a 1 one_pos,
    H.regular (-a) 1 one_pos, H.segment c (k+1) (by omega), H.segment (-c) (k+1) (by omega),
    he, hM] with s h₁ h₂ h₃ h₇ hp hn h₄ h₅ h₆ hs
  change num X.D.factors s / den X.D.factors s =
    _ * (num D'.factors s / den D'.factors s) * _
  have hb : pair H.P a 1 s ≠ 0 := mul_ne_zero hp hn
  rw [h₁, h₂, h₃, h₇, string_bottom H.P s C.hd, string_split H.P s C.hd ht, h₆,
    ← raw_pair hr H.hq H.unitary X.D.b C.hd ht s, ← h₄, ← h₅]
  exact cancel_mixed _ _ _ _ _ _ _ _ _ hb hs hm

end Langlands.Endoscopy.CoTempered
