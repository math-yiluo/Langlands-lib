import Langlands.Covering.KazhdanPatterson.KPIntertwinedWordTrace
import Langlands.Automorphic.GeneralLinearCuspidalDatumIntervalComponentFromGram

/-! # Nonconstant imaginary twists of interval blocks in the continuous trace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open MeasureTheory Filter
open scoped Classical

namespace Langlands.KazhdanPatterson

open Langlands.Unramified Langlands.Global Langlands.BaseChange KPSphericalCuspidalFamily CompletionPadic
open Langlands.Analysis.OperatorIdeals GeneralLinearResidual Langlands.Automorphic.DiscreteHeckeIsolation

variable {r : ℕ}

section Twist

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family of eigenvalues obtained from a nonconstant linear family of
imaginary translations of the interval centres at fixed determinant. -/
def IsKPIntervalTwist (u : E → Eigenvalues (r+1)) : Prop :=
  ∃ (k : ℕ) (m d : Fin k → ℕ) (hsize : ∑ i, m i * d i = r+1)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ) (L : E →ₗ[ℝ] IntervalCentreSpace m d),
    (∀ i, 0 < m i) ∧ (∀ i, 0 < d i) ∧ 1 < q ∧ L ≠ 0 ∧
    ∀ x, u x = intervalEigenvalues m d hsize a q (L x)

namespace IsKPIntervalTwist

variable {k : ℕ} {m d : Fin k → ℕ} {q : ℝ} {u : E → Eigenvalues (r+1)}

theorem full (hk : 1 < k) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (hsize : ∑ i, m i * d i = r+1) (a : ∀ i, Fin (m i * d i) → ℂˣ) (hq : 1 < q) :
    IsKPIntervalTwist (intervalEigenvalues m d hsize a q) := by
  have hdim : 0 < Module.finrank ℝ (IntervalCentreSpace m d) := by
    rw [finrank_intervalCentreSpace m d (by omega) hm hd]
    omega
  obtain ⟨s, hs⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
  refine ⟨k,m,d,hsize,a,q,LinearMap.id,hm,hd,hq,?_,fun x => rfl⟩
  intro h
  exact hs (LinearMap.congr_fun h s)

/-- A multiset identity per spectral variable suffices. Numbering is
only needed for the constant spectra of the individual blocks. -/
theorem of_blocks (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (hsize : ∑ i, m i * d i = r+1) (b : ∀ i, Eigenvalues (m i * d i)) (hq : 1 < q)
    {L : E →ₗ[ℝ] IntervalCentreSpace m d} (hL : L ≠ 0)
    (hu : ∀ x, (u x : Multiset ℂˣ) =
      ∑ i, (Eigenvalues.scale (intervalPhase m d q (L x) i) (b i) : Multiset ℂˣ)) :
    IsKPIntervalTwist u := by
  choose a ha using fun i => Eigenvalues.ofTuple_surjective _ (b i)
  refine ⟨k,m,d,hsize,a,q,L,hm,hd,hq,hL,fun x => ?_⟩
  apply Sym.ext
  rw [hu, coe_intervalEigenvalues]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ha i, Eigenvalues.scale, Sym.coe_map, Fin.univ_val_map]
  simp only [mul_comm (intervalPhase m d q (L x) i)]
  rfl

theorem power (hu : IsKPIntervalTwist u) {n : ℕ} (hn : 0 < n) :
    IsKPIntervalTwist (fun x => Eigenvalues.power (u x) n) := by
  obtain ⟨k,m,d,hsize,a,q,L,hm,hd,hq,hL,he⟩ := hu
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨k,m,d,hsize,fun i j => a i j ^ n,q,(n : ℝ) • L,hm,hd,hq,
    smul_ne_zero hn' hL,fun x => ?_⟩
  apply Sym.ext
  simp only [he, Eigenvalues.power, Sym.coe_map]
  change ((Finset.univ : Finset (Σ i, Fin (m i * d i))).val.map
    (fun j => a j.1 j.2 * intervalPhase m d q (L x) j.1)).map (fun z => z ^ n) =
    (Finset.univ : Finset (Σ i, Fin (m i * d i))).val.map
      (fun j => a j.1 j.2 ^ n * intervalPhase m d q (((n : ℝ) • L) x) j.1)
  rw [Multiset.map_map]
  apply congrArg (fun f => Multiset.map f (Finset.univ : Finset (Σ i, Fin (m i * d i))).val)
  funext j
  rw [Function.comp_apply, mul_pow]
  congr 1
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_intervalPhase, coe_intervalPhase, ← Complex.exp_nat_mul]
  change Complex.exp _ = Complex.exp (((-Real.log q * ((n : ℝ) * (L x).val j.1) : ℝ) : ℂ) * Complex.I)
  push_cast
  ring_nf

theorem rotating [MeasurableSpace E] (hu : IsKPIntervalTwist u) (μ : Measure E) (c : E → ℂ) :
    KPRotatingRoot μ c u := by
  obtain ⟨k,m,d,hsize,a,q,L,hm,hd,hq,hL,he⟩ := hu
  obtain ⟨x,i,hi⟩ : ∃ x i, (L x).val i ≠ 0 := by
    by_contra! h
    exact hL (LinearMap.ext fun x => Subtype.ext (funext (h x)))
  let j : Fin (m i * d i) := ⟨0, Nat.mul_pos (hm i) (hd i)⟩
  let P : E →ₗ[ℝ] ℝ := (LinearMap.proj i).comp ((intervalCentreForm m d).ker.subtype.comp L)
  have hP : P ≠ 0 := fun h => hi (LinearMap.congr_fun h x)
  refine ⟨a i j,(-Real.log q) • P,smul_ne_zero (neg_ne_zero.mpr (Real.log_pos hq).ne') hP,
    Eventually.of_forall fun y _ => ?_⟩
  rw [he]
  refine ⟨a i j * intervalPhase m d q (L y) i, Sym.mem_coe.mp ?_, rfl⟩
  exact Multiset.mem_map.mpr ⟨⟨i,j⟩, by simp, rfl⟩

theorem continuous_scalar [LocallyCompactSpace E] (hu : IsKPIntervalTwist u)
    {p : ℕ} [Fact p.Prime] (F : PadicField p) (j : Fin (r+2)) :
    Continuous fun x => standardHeckeScalar F (u x) j := by
  obtain ⟨k,m,d,hsize,a,q,L,hm,hd,hq,hL,he⟩ := hu
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  simp only [he]
  exact (continuous_standardHeckeScalar_intervalEigenvalues m d hsize a q F j).comp
    L.continuous_of_finiteDimensional

end IsKPIntervalTwist
end Twist

section Series

variable {J : Type} [Countable J] {E : J → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [∀ i, LocallyCompactSpace (E i)]
  {K : Type} [Field K] [NumberField K] {V : Finset (Global.FinitePlace K)}
  {H : ∀ i, E i → Type*} [∀ i x, NormedAddCommGroup (H i x)]
  [∀ i x, InnerProductSpace ℂ (H i x)] [∀ i x, CompleteSpace (H i x)]
local notation "W" => {v // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool

/-- The continuous contribution of interval twists is diffuse at each
good place. Only the empty trace needs an integrability hypothesis. -/
theorem KPDiffuseWordExpansion.of_interval_series (μ : ∀ i, Measure (E i))
    [∀ i, (μ i).IsAddHaarMeasure]
    (A B : ∀ i x, H i x →L[ℂ] H i x) (Y : ∀ i x, Letter → H i x →L[ℂ] H i x)
    (u : ∀ i, E i → W → Eigenvalues (r+1))
    (hu : ∀ i v, IsKPIntervalTwist (fun x => u i x v))
    (hb : ∀ v : W, ∀ j : Fin (r+2), ∃ M : ℝ, ∀ i, ∀ᵐ x ∂μ i, ‖Y i x (v,j,false)‖ ≤ M)
    (hy : ∀ i, ∀ᵐ x ∂μ i, ∀ a y, Y i x a (A i x y) = heckeLetters (u i x) a • A i x y)
    (hc : ∀ i, ∀ᵐ x ∂μ i, IsTraceClass (B i x ∘L A i x))
    (hd : ∀ i, Integrable (fun x => operatorTrace (B i x ∘L A i x)) (μ i))
    (hs : Summable fun i => ∫ x, ‖operatorTrace (B i x ∘L A i x)‖ ∂μ i) (w : W) :
    KPDiffuseWordExpansion V r w (fun l =>
      ∑' i, ∫ x, kpIntertwinedWordTrace (A i x) (B i x) (Y i x) l ∂μ i) :=
  of_operator_series μ A B Y u (fun v j i =>
    ((hu i v).continuous_scalar (padicField v.val) j).aestronglyMeasurable) hb hy
      (fun i => (hu i w).rotating _ _) hc hd hs

end Series
end Langlands.KazhdanPatterson
