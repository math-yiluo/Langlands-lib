import Langlands.Covering.KazhdanPatterson.KPTraceSpinOrbitalIdentity
import Langlands.Covering.KazhdanPatterson.KPTraceAbelTwo
import Langlands.Covering.KazhdanPatterson.KPTraceSpinDiagonal
import Langlands.Covering.KazhdanPatterson.KPArchRegularMatch
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry

/-! # Orbital transfer for the real spin cover in dimension two -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory NumberField WeilHilbertSymbol BaseChange TraceFormula QuotientIntegration
open JacquetLanglands _root_.MeasureTheory _root_.MeasureTheory.Measure
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open scoped Classical CompactlySupported Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

attribute [local instance] realSpinKP_t2Space
open KPArchRadial
open scoped ComplexConjugate

local notation "G" => GeneralLinear 2 ℝ
local notation "U" => Matrix.unitaryGroup (Fin 2) ℝ

/-- The sign of the square on the two-dimensional principal section. -/
def realSpinSignTwo (x : G) : ℤˣ :=
  if 0 < x.val.det ∧ x.val.trace < 0 then -1 else 1

private theorem pair_sign_two (a b : ℂ) (x : G) (hd : a * b = (x.val.det : ℂ))
    (ht : a + b = (x.val.trace : ℂ)) : kpTraceRealPairSign a b = realSpinSignTwo x := by
  have hd' := congrArg Complex.re hd
  have ht' := congrArg Complex.re ht
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re] at hd' ht'
  unfold kpTraceRealPairSign realSpinSignTwo
  by_cases h : conj a = b
  · rw [ite_eq_left h, kpTraceRealSign]
    subst b
    simp only [Complex.conj_re, Complex.conj_im] at hd' ht'
    have hp : 0 < x.val.det := lt_of_le_of_ne (by nlinarith [sq_nonneg a.re, sq_nonneg a.im])
      (Matrix.GeneralLinearGroup.det_ne_zero x).symm
    simp [hp, show x.val.trace < 0 ↔ a.re < 0 by constructor <;> intro <;> linarith]
  rw [ite_eq_right h]
  have hi := congrArg Complex.im hd
  have hj := congrArg Complex.im ht
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im] at hi hj
  have ha : a.im = 0 := by
    have he : a.im * (b.re - a.re) = 0 := by linear_combination hi - a.re * hj
    exact (mul_eq_zero.mp he).resolve_right fun e => h (Complex.ext (sub_eq_zero.mp e).symm
      (by rw [Complex.conj_im]; linarith))
  have hb : b.im = 0 := by linarith
  rw [ha, zero_mul, sub_zero] at hd'
  have iff_neg : 0 < x.val.det ∧ x.val.trace < 0 ↔ a.re < 0 ∧ b.re < 0 := by
    rw [← hd', ← ht']
    constructor
    · rintro ⟨hp,hn⟩
      exact (mul_pos_iff.mp hp).resolve_left (fun h => (add_pos h.1 h.2).not_gt hn)
    · rintro ⟨ha',hb'⟩
      exact ⟨mul_pos_of_neg_of_neg ha' hb', add_neg ha' hb'⟩
  simp [ha, hb, iff_neg]

private theorem trace_inv_conj_two {F : Type} [Field F] (p y : GeneralLinear 2 F) :
    (p⁻¹ * y * p).val.trace = y.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

private theorem det_inv_conj_two {F : Type} [Field F] (p y : GeneralLinear 2 F) :
    (p⁻¹ * y * p).val.det = y.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

variable {x : G} {g : GeneralLinear 2 ℂ} {z : Fin 2 → ℂˣ}

private theorem trace_diag_two
    (hg : g⁻¹ * Matrix.GeneralLinearGroup.map Complex.ofRealHom x * g = diagonalUnits z) :
    (z 0 : ℂ) + z 1 = (x.val.trace : ℂ) := by
  change _ = Complex.ofRealHom x.val.trace
  rw [AddMonoidHom.map_trace]
  change _ = (Matrix.GeneralLinearGroup.map Complex.ofRealHom x).val.trace
  rw [← trace_inv_conj_two g, hg, diagonalUnits_val, Matrix.trace_diagonal, Fin.sum_univ_two]

theorem kpTraceRealRootSign_two
    (hg : g⁻¹ * Matrix.GeneralLinearGroup.map Complex.ofRealHom x * g = diagonalUnits z) :
    kpTraceRealRootSign (fun i => (z i : ℂ)) = realSpinSignTwo x := by
  have hp : (Finset.univ : Finset (KPIndexPair 2)) = {⟨(0,1),by decide⟩} := by decide
  rw [kpTraceRealRootSign, hp, Finset.prod_singleton]
  refine pair_sign_two (z 0) (z 1) x ?_ (trace_diag_two hg)
  change _ = Complex.ofRealHom x.val.det
  rw [RingHom.map_det]
  change _ = (Matrix.GeneralLinearGroup.map Complex.ofRealHom x).val.det
  rw [← det_inv_conj_two g, hg, diagonalUnits_val, Matrix.det_diagonal, Fin.prod_univ_two]

private theorem trace_ne_zero_two
    (hg : g⁻¹ * Matrix.GeneralLinearGroup.map Complex.ofRealHom x * g = diagonalUnits z)
    (hz : Function.Injective (z ^ 2)) : x.val.trace ≠ 0 := by
  intro he
  have h := trace_diag_two hg
  rw [he, Complex.ofReal_zero] at h
  apply (show (0 : Fin 2) ≠ 1 by decide)
  apply hz
  apply Units.ext
  simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, eq_neg_of_add_eq_zero_left h, neg_sq]

theorem kpTrace_regular_square_of_diagonal {m : ℕ} {y : GeneralLinear m ℝ}
    {p : GeneralLinear m ℂ} {w : Fin m → ℂˣ}
    (hp : p⁻¹ * Matrix.GeneralLinearGroup.map Complex.ofRealHom y * p = diagonalUnits w)
    (hw : Function.Injective (w ^ 2)) : IsRegularSemisimple (y ^ 2) := by
  change (y ^ 2).val.charpoly.Separable
  rw [← Polynomial.separable_map Complex.ofRealHom, ← Matrix.charpoly_map]
  change (Matrix.GeneralLinearGroup.map Complex.ofRealHom (y ^ 2)).val.charpoly.Separable
  have hpow : p⁻¹ * Matrix.GeneralLinearGroup.map Complex.ofRealHom y ^ 2 * p =
      diagonalUnits (w ^ 2) := by
    rw [map_pow, ← hp]
    simp only [sq, mul_assoc, mul_inv_cancel_left]
  rw [← BaseChange.charpoly_conj p, map_pow, hpow]
  exact (kp_isRegularSemisimple_diagonalUnits_iff _).mpr hw

private theorem trace_square_bound_two (ht : x.val.trace ≠ 0) : -2 < realTrace (x ^ 2) := by
  have he : (x ^ 2).val.trace = x.val.trace ^ 2 - 2 * x.val.det := by
    simp only [sq, Units.val_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.det_fin_two]
    ring
  rw [trace_bound_iff, he, sq x, radius_mul, ← sq (radius x), radius, Real.norm_eq_abs,
    Real.sq_sqrt (abs_nonneg _)]
  linarith [le_abs_self x.val.det, sq_pos_of_ne_zero ht]

variable {c : ℤ} {f : C_c(G,ℂ)} {u : (realSpinKPCocycle 2 c).Extension → ℂ}

theorem RealSpinCover.IsAbelPair.signed_square_two (h : (realSpinKPModel 2 c).IsAbelPair f u)
    (ht : x.val.trace ≠ 0) : u (realSignedSquare c (realSpinSignTwo x) x) =
      halfTransfer f (x ^ 2) := by
  obtain ⟨σ⟩ := PolarSection.nonempty (realSpinKP_isCoveringMap 2 c)
  rw [realSpinSignTwo, ← realSpin_principal_square c σ x ht]
  have hd : 0 < (x ^ 2).val.det := by
    rw [sq, Units.val_mul, Matrix.det_mul, ← sq]
    exact sq_pos_of_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero x)
  have hp := fun τ : PolarSection (realSpinKPModel 2 c).proj =>
    h.principal_two τ hd (trace_square_bound_two ht)
  rw [realSpinKPModel_proj] at hp
  exact hp σ

theorem realSpinOrbitalIdentity_two (c : ℤ) : RealSpinOrbitalIdentity 2 c := by
  intro f u h x g z hg hz ν hν hi
  have ht := trace_ne_zero_two hg hz
  have hs : ∀ (k l : U) y, f (Unitary.toUnits k * y * Unitary.toUnits l) = f y := by
    intro k l y
    exact (h.2.1 ⟨Unitary.toUnits l, l.property⟩ _).trans (h.1 ⟨Unitary.toUnits k, k.property⟩ y)
  have he : orbitalIntegral x ν (u ∘ realSignedSquare c (realSpinSignTwo x)) =
      orbitalIntegral x ν (fun y => halfTransfer f (y ^ 2)) := by
    apply integral_congr_ae
    filter_upwards with q
    rw [← Quotient.out_eq q]
    let p := Quotient.out q
    change u (realSignedSquare c (realSpinSignTwo x) (p⁻¹ * x * p)) =
      halfTransfer f ((p⁻¹ * x * p) ^ 2)
    have he' : realSpinSignTwo (p⁻¹ * x * p) = realSpinSignTwo x := by
      rw [realSpinSignTwo, trace_inv_conj_two, det_inv_conj_two, realSpinSignTwo]
    rw [← he']
    exact h.signed_square_two (by rwa [trace_inv_conj_two])
  rw [kpTraceRealRootSign_two hg, he, ← Complex.real_smul, ← Complex.real_smul]
  let e := ContinuousMulEquiv.refl G
  rcases real_split_or_elliptic (kpTrace_regular_square_of_diagonal hg hz) with
      ⟨p,a,b,hp,hab⟩ | ⟨p,hp,hn⟩
  · have hab' : a ≠ b := fun eq => hab (congrArg (· ^ 2) eq)
    obtain ⟨d,hd⟩ := split_power_orbital e x p hp hab' ν hi volume
    have h₁ := hd 1 (by simpa using hab') f f.continuous (sliceInvariant_of_bi hs)
    have h₂ := hd 2 hab (halfTransfer f) (continuous_halfTransfer f.continuous)
      (sliceInvariant_halfTransfer f)
    simp only [Module.finrank_self, pow_one] at h₁ h₂
    rw [integral_triangle_halfTransfer volume rfl hs a b] at h₂
    exact h₁.trans h₂.symm
  · have ht' : realTrace x ≠ 0 := by
      rw [realTrace_eq]
      exact mul_ne_zero (inv_ne_zero (radius_pos _).ne') ht
    exact elliptic_square_orbital e x p hp hn ht' ν hi f.continuous hs

end Langlands.KazhdanPatterson
