import Langlands.Covering.KazhdanPatterson.KPTracePairTest
import Langlands.Covering.KazhdanPatterson.KPTracePairAbel

/-! # Transfer from split replacements to a complex conjugate pair -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.Topology GeneralLinear BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.Archimedean (unitaryCompact)
open Langlands.Global.RankinSelbergGlobal
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator NNReal ENNReal
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance glBorel (k : ℕ) : MeasurableSpace (GeneralLinear k ℝ) := borel _
private local instance glBorelSpace (k : ℕ) : BorelSpace (GeneralLinear k ℝ) := ⟨rfl⟩
private local instance glSecondCountable (k : ℕ) : SecondCountableTopology (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
private local instance glLocallyCompact (k : ℕ) : LocallyCompactSpace (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.locallyCompactSpace

attribute [local instance] realOrbitQuotient_t2 realOrbitQuotient_countable
  realOrbitQuotient_locallyCompact

open scoped CompactlySupported
open KTheory NumberField
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
variable {k : ℕ} [NeZero k] {y : GeneralLinear k ℝ} {v : GeneralLinear 2 ℝ}
local notation "B" => realPairShape k
local notation "G" => GeneralLinear (k+2) ℝ
local notation "Y" => GeneralLinear k ℝ
local notation "V" => GeneralLinear 2 ℝ
local notation "U" => (B).unipotentRadical ℝ
local notation "O" => Matrix.unitaryGroup (Fin (k+2)) ℝ
local notation "P[" x "]" => twistedOrbitFunction (MonoidHom.id _) x id
local notation "W[" x "]" => Real.sqrt ‖weylDiscriminant x‖
local notation "D[" c "]" => realSpinKPModel (k+2) c
local notation "E[" c "]" => (realSpinKPCocycle (k+2) c).Extension
local notation "Q" => LeftQuotient (glCentralizer y)
open Langlands.Covering.CentralCover KPArchRadial
attribute [local instance] realSpinKP_t2Space
local notation "R" => realPairRestriction k
local notation "J[" c "]" => coverPullbackToAmbient (D[c]).proj (R).i
local notation "T[" c "]" => CoverPullback (D[c]).proj (R).i
local notation "C₂[" c "]" => (R).pullback (D[c])

private theorem orbit_pair_invariants (p w : V) :
    (p⁻¹*w*p).val.trace = w.val.trace ∧ (p⁻¹*w*p).val.det = w.val.det := by
  constructor
  · rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul]
  · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

private theorem descended_pair_elliptic {c : ℤ} {s : ℤˣ} (μ : RealOrbitMeasure y)
    (η : Measure U) [η.IsHaarMeasure] (ν : RealOrbitMeasure v)
    (hv : IsComplexScalar v) (hn : v.val 0 1 ≠ 0) (ht : v.val.trace ≠ 0)
    {u : E[c] → ℂ} {f : C_c(V,ℂ)} (polarSec : PolarSection (C₂[c]).proj)
    (h : (C₂[c]).IsAbelPair f (realPairSpinTest μ η c s u)) :
    W[v] • orbitalIntegral v ν.μ f =
      W[v ^ 2] • orbitalIntegral v ν.μ (realPairSquare μ η c (s * realSpinSignTwo v) u) := by
  have he : orbitalIntegral v ν.μ (realPairSquare μ η c (s * realSpinSignTwo v) u) =
      orbitalIntegral v ν.μ (fun w => halfTransfer f (w ^ 2)) := by
    apply integral_congr_ae
    filter_upwards with q
    rw [← Quotient.out_eq q]
    let p := Quotient.out q
    let w := p⁻¹*v*p
    change realPairSquare μ η c (s * realSpinSignTwo v) u w = halfTransfer f (w ^ 2)
    obtain ⟨h₁,h₂⟩ := orbit_pair_invariants p v
    have hs : realSpinSignTwo w = realSpinSignTwo v := by
      simp only [realSpinSignTwo,w,h₁,h₂]
    have htw : w.val.trace ≠ 0 := by rwa [show w.val.trace = v.val.trace from h₁]
    have hdw : 0 < w.val.det := by rw [show w.val.det = v.val.det from h₂]; exact hv.det_pos
    have hd' : 0 < (w ^ 2).val.det := by
      rw [sq, Units.val_mul, Matrix.det_mul]; exact mul_pos hdw hdw
    rw [← hs,realPairSquare_eq_principal μ η c s u polarSec w hdw htw]
    exact h.principal_two polarSec hd' (realPair_square_trace_bound htw)
  rw [he]
  have ht' : realTrace v ≠ 0 := by
    rw [realTrace_eq]
    exact mul_ne_zero (inv_ne_zero (radius_pos _).ne') ht
  have hs (a b : Matrix.unitaryGroup (Fin 2) ℝ) (w : V) :
      f (Unitary.toUnits a * w * Unitary.toUnits b) = f w :=
    (h.2.1 ⟨Unitary.toUnits b,b.property⟩ _).trans (h.1 ⟨Unitary.toUnits a,a.property⟩ w)
  let e := ContinuousMulEquiv.refl V
  have he' : (1 : V)⁻¹ * e v * 1 = v := by rw [inv_one,one_mul,mul_one]; rfl
  exact elliptic_square_orbital e v 1 (by rwa [he']) (by rwa [he']) ht' ν.μ ν.invariant
    f.continuous hs

/-- A complex conjugate pair can be treated after splitting it into two arbitrary
positive eigenvalues away from finitely many exclusions. -/
theorem realSpinBlockStep (c : ℤ) : RealSpinBlockStep k c := by
  intro f u h y v hd hd' hv hn ht s S hS
  have hy := (realPairBlock_regular hd).1
  have hy' := (realPairBlock_regular (by rw [← realPairBlock_pow]; exact hd' :
    IsRegularSemisimple (realPairBlock (y ^ 2) (v ^ 2)))).1
  obtain ⟨μ⟩ := RealOrbitMeasure.nonempty hy
  obtain ⟨ν⟩ := RealOrbitMeasure.nonempty (realPairBlock_regular hd).2
  let : LocallyCompactSpace U := (B).unipotentRadicalLocallyCompactSpace ℝ
  let η : Measure U := Measure.haar
  have : η.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  obtain ⟨polarSec⟩ := PolarSection.nonempty (C₂[c]).covering
  have hu := h.2.2.1
  have hk := h.2.2.2.1
  have hr := h.2.2.2.2.1
  obtain ⟨hl,hf⟩ := h.realPairTest_bi μ η hy
  obtain ⟨hc,hs⟩ := realPairSpinTest_regular μ η s hy' hu hk
  have htest : (C₂[c]).IsAbelPair (realPairTest μ η hy f) (realPairSpinTest μ η c s u) := by
    refine RealSpinCover.isAbelPair_of_pair_split (H := realPairSquare μ η c s u) polarSec hl hf hc hs
      (realPairSpinTest_radial μ η s hy' hu hk hr) (continuous_realPairSquare μ η hy' c s hu hk)
      (h.realPairSquare_conj μ η s) ?_ S ?_
    · intro w hw hw'
      have he : realSpinSignTwo w = 1 := ite_eq_right (fun h => hw'.not_gt h.2)
      simpa only [he, mul_one] using
        realPairSquare_eq_principal μ η c s u polarSec w hw hw'.ne'
    · intro a b ha hb hab ha' hb'
      obtain ⟨hd₁,hd₂,hm⟩ := hS a b ha hb hab ha' hb'
      obtain ⟨ρ⟩ := RealOrbitMeasure.nonempty (realPairBlock_regular hd₁).2
      exact ⟨ρ,(h.matchAt_pair_iff hd₁ hd₂ μ ρ η s).mp hm⟩
  apply (h.matchAt_pair_iff hd hd' μ ν η (s * realSpinSignTwo v)).mpr
  exact descended_pair_elliptic μ η ν hv hn ht polarSec htest

end Langlands.KazhdanPatterson
