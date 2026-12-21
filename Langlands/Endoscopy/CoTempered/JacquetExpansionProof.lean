import Langlands.Endoscopy.CoTempered.JacquetExpansion

/-! # The normalized factor comparison in the first Jacquet step -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Filter JacquetBlocks JacquetGamma
open scoped _root_.Topology
universe u g r i o w

namespace JacquetGamma
variable {W : Type w} [DecidableEq W]

theorem Line.spectral {A : StarFactors.{u}} {φ : Multiset (W × ℕ)} {Δ : Multiset (W × ℤ × ℕ)}
    {H : Family A φ Δ} {b a : W} (L : Line H b a) (hw : WeilSpectrumStatement.{u,u}) :
    (∀ z ∈ H.spectrum a, ‖z‖ = 1) ∧ (H.spectrum a).map (·⁻¹) = H.spectrum a ∧
      (H.spectrum a).count 1 = if b = a then 1 else 0 := by
  have h := hw A.F A.E A.lift L.σ (H.ρ a) L.trivial (H.second a) L.temp L.temp'
  have hσ := L.self
  have hρ := L.self'
  unfold Family.spectrum
  rw [L.conjugate]
  cases he : A.lift <;> rw [he] at h hσ hρ <;> obtain ⟨h1,h2,h3⟩ := h hσ hρ <;>
    refine ⟨h1,h2,?_⟩ <;> simpa only [L.label] using h3 L.simple L.simple'

variable {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)
    (q : ℝ) (Z : W → Multiset ℂ) (n : ℕ)

private theorem original_prod (s : ℂ) :
    initialNumerator q Z n φ s =
      initialNumerator q Z n (φ - removedA C.ρ C.d C.t C.m) s *
        initialString q (Z C.ρ) n C.d s ^ (C.m-1) * initialString q (Z C.ρ) n C.t s := by
  have hr : removedA C.ρ C.d C.t C.m ≤ φ :=
    removedA_le rfl (C.mem _ C.dt le_rfl C.parity)
  conv_lhs => rw [← tsub_add_cancel_of_le hr]
  simp [initialNumerator, removedA, mul_assoc]

private theorem smaller_prod (s : ℂ) :
    initialNumerator q Z n (residualA φ C.ρ C.d C.t C.m) s =
      initialNumerator q Z n (φ - removedA C.ρ C.d C.t C.m) s *
        initialString q (Z C.ρ) n (C.d-2) s ^ C.m := by
  by_cases hd : 2 < C.d
  · simp [initialNumerator, residualA, added, hd]
  · have h0 : initialString q (Z C.ρ) n (C.d-2) s = 1 := by
      simp [initialString, show C.d-2 = 0 by omega]
    simp [initialNumerator, residualA, added, hd, h0]

private theorem ordinary_prod (Δ : Multiset (W × ℤ × ℕ)) (s : ℂ) :
    initialDenominator q Z n (extendA C Δ) s = initialDenominator q Z n Δ s *
      pair (initialBlock q (Z C.ρ) n) ((C.d : ℤ)-1) 1 s ^ (C.m-1) *
      pair (initialBlock q (Z C.ρ) n) ((C.d : ℤ)-1+((C.t-C.d)/2 : ℕ)) ((C.t-C.d)/2+1) s := by
  simp only [initialDenominator, extendA, twists, Multiset.map_add, Multiset.map_nsmul,
    Multiset.map_singleton, Multiset.prod_add, Multiset.prod_nsmul, Multiset.prod_singleton, pair]

private theorem scale_source (a b c e z : ℂ) (hz : z ≠ 0) {d t m k : ℕ}
    (hd : 2 ≤ d) (ht : t = d + 2*k) (hm : 0 < m) :
    e * z^(2*(m+k)) * (a * b^(m-1) * c) =
      e * a / z^((d-2)*m) * (z^d * b)^(m-1) * (z^t * c) := by
  have h : d*(m-1)+t = (d-2)*m+2*(m+k) := by
    obtain ⟨d',rfl⟩ : ∃ d', d = d'+2 := ⟨d-2,by omega⟩
    obtain ⟨m',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [ht, Nat.add_sub_cancel, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  rw [mul_pow, ← pow_mul]
  have he : z^(d*(m-1)) * z^t = z^((d-2)*m) * z^(2*(m+k)) := by
    rw [← pow_add, h, pow_add]
  calc
    _ = e * a / z^((d-2)*m) * (z^((d-2)*m) * z^(2*(m+k))) * b^(m-1) * c := by
      rw [← mul_assoc (_ / _) _ _, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
      ring
    _ = _ := by rw [← he]; ring

private theorem scale_target (a b e z : ℂ) (hz : z ≠ 0) (d m : ℕ) :
    e * (a * b^m) = e * a / z^(d*m) * (z^d * b)^m := by
  rw [mul_pow, ← pow_mul, ← mul_assoc (_ / _) _ _, div_mul_cancel₀ _ (pow_ne_zero _ hz), mul_assoc]

private theorem scale_ordinary (a b c e z : ℂ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    e * z^(2*(m+k)) * (a * b^(m-1) * c) =
      e * a * (z^(2*1) * b)^(m-1) * (z^(2*(k+1)) * c) := by
  rw [mul_pow, ← pow_mul, show 2*(m+k) = 2*1*(m-1)+2*(k+1) by omega, pow_add]
  ring

end JacquetGamma

theorem jacquetExpansion : JacquetExpansionStatement.{u,g,r,i,o,w} := by
  intro ht hw hb hs W _ X Y C hn hφ M
  let q := residueCardinality X.D.factors.F X.D.factors.E
  let Z := M.source.spectrum
  let n := X.D.b
  let k := (C.t-C.d)/2
  have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem _ le_rfl C.dt rfl)
  have htk : C.t = C.d + 2*k := by
    have := C.dt
    have := C.parity
    unfold k
    omega
  have hq : 1 < q := (fieldData X.D.factors.F X.D.factors.E).one_lt_residueCardinality_real
  obtain ⟨hu,hi,h1⟩ := M.line.spectral hw
  have hz : ∀ z ∈ Z C.ρ, z ≠ 0 := by
    intro z h he
    have := hu z h
    simp [he] at this
  have B := hb hs q (Z C.ρ) n hq hz
  obtain ⟨r,hr,he⟩ := exists_scale X.D.factors Y.D.factors (N := 2*(C.m+k)) (by omega)
  let P := initialBlock q (Z C.ρ) n
  let U := initialNumerator q Z n (X.φ₀ - removedA C.ρ C.d C.t C.m)
  refine ⟨⟨q,hq,Z C.ρ,hu,hi,h1,scale r P,
    fun s => epsilon Y.D.factors s * U s / (r s)^((C.d-2)*C.m),
    fun c l hl => regular_scale hr (B.regular c l hl),?_,?_,?_,?_⟩⟩
  · intro c l hl
    filter_upwards [B.segment c l hl] with s h
    rw [segment_scale hr]
    exact h
  · filter_upwards with s
    rw [M.source.numerator ht, he, original_prod C, string_scale, string_scale]
    dsimp only [P]
    rw [B.center, B.center]
    exact scale_source _ _ _ _ _ (hr s) C.hd htk hm
  · filter_upwards with s
    rw [M.target.numerator ht, M.field, M.spectrum, hφ]
    change epsilon Y.D.factors s * initialNumerator q Z Y.D.b _ s = _
    rw [hn, smaller_prod C, string_scale]
    dsimp only [P]
    rw [B.center]
    exact scale_target _ _ _ _ (hr s) _ _
  · filter_upwards with s
    rw [M.source.denominator ht, M.target.denominator ht, M.field, M.spectrum, he,
      ordinary_prod C, pair_scale, pair_scale]
    have hlen : Y.D.factors.b.val = X.D.factors.b.val := hn
    rw [hlen]
    exact scale_ordinary _ _ _ _ _ hm k

end Langlands.Endoscopy.CoTempered
