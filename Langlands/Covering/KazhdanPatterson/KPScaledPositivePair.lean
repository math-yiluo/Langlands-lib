import Langlands.Covering.KazhdanPatterson.KPTracePositivePair
import Langlands.Covering.KazhdanPatterson.KPScaledPowerMatch
import Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre

/-! # Positive matching pairs from scaled compact characters -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open MeasureTheory GeneralLinear BaseChange HarmonicAnalysis EllipticTrace LocalField
open scoped ComplexOrder KPTracePlace
attribute [local instance] trivialCoefficientAction
open private KPTracePlace.scalar_sum KPTracePlace.normalize from
  Langlands.Covering.KazhdanPatterson.KPTracePositivePair

theorem KPTracePlace.factor_pos {m n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace m n c) :
    0 < p.factor := by
  have ha := (residueNormalizedAbsoluteValue p.F).pos p.hn
  have hb := kpCharacterLiftConstant_pos p.F (m+1) n c
  unfold factor
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact Complex.zero_lt_real.mpr (mul_pos (pow_pos ha _) (inv_pos.mpr hb))

def KPScaledPositivePairStatement : Prop :=
  ∀ {m n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace m n c) {W : Set p.Lin},
    HasScaledPowerMatch p.hn p.K p.H c p.D W →
    ∀ φ : SchwartzBruhat p.Lin, IsScaledTest n W φ →
    Character.distribution p.μ p.π.representation p.hs.isAdmissible φ ≠ 0 → p.HasPositivePair

theorem kpScaledPositivePair : KPScaledPositivePairStatement := by
  intro m n _ c p W hw φ hφ ht
  obtain ⟨J,q,l,A,ft,d,hjo,hjc,hl,rfl,hao,hac,hft,hdet,hd,hstar⟩ := hw p.ε φ hφ
  obtain ⟨μ,hμ,hm⟩ := kpCentralMatching_of_orbital (Nat.succ_pos m) p.hn p.hζ p.K p.H c
    p.hH p.diagonal p.D p.μZ
  let f := ((d : ℂ) • rootSum n l : SchwartzBruhat p.Lin)
  have hmatch := hm p.ε f ft hdet hstar
  obtain ⟨b,hb,heq⟩ := KPTracePlace.normalize p μ ft
  refine ⟨(f,b • ft),?_,?_,?_⟩
  · intro ω hω χ hε hχ x hx
    have h := hmatch ω hω χ hε hχ x hx
    rw [← heq χ] at h
    exact h
  · change 0 < p.factor * Character.distribution p.μ p.π.representation p.hs.isAdmissible f
    unfold f
    rw [map_smul,smul_eq_mul,KPTracePlace.scalar_sum p]
    have hn : (0 : ℂ) < n := by exact_mod_cast NeZero.pos n
    exact mul_pos p.factor_pos (mul_pos (Complex.zero_lt_real.mpr hd) (mul_pos hn
      ((kpCompactCharacterDetection p.μ J hjo hjc l hl p.π.representation p.hs.isAdmissible).2 q ht)))
  · intro a
    change 0 ≤ Character.distribution p.ν a.L.obj.representation a.ha (b • ft)
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg hb.le (kpCompactCharacterDetection p.ν A hao hac ft hft
      a.L.obj.representation a.ha).1

#check KPScaledPositivePairStatement
end Langlands.KazhdanPatterson
