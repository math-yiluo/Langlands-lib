import Langlands.TraceFormula.CompactOperatorTraceReplacement
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace
import Batteries.Tactic.OpenPrivate

/-! # Isolating a nonzero archimedean eigenvalue in an infinite trace comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson
open Langlands.TraceFormula Langlands.Analysis.OperatorIdeals Module.End
open scoped Classical
open private trace_power_hasSum hasEigenvalue_norm_le zero_of_moments from
  Langlands.TraceFormula.CompactOperatorTraceReplacement

/-- Positive-power traces with multiplicities on a uniformly bounded real spectrum.
The zero eigenvalue can be omitted even in the presence of an infinite kernel. -/
def KPTracePowerValues (R : ℝ) (u : ℕ → ℂ) (m : ℂ → ℕ) : Prop :=
  (∀ z, m z ≠ 0 → starRingEnd ℂ z = z ∧ ‖z‖ ≤ R) ∧
  ∀ k : ℕ, HasSum (fun z : ℂ => (m z : ℂ) * z ^ (k+1)) (u k)

namespace KPTracePowerValues
variable {R : ℝ} {u : ℕ → ℂ} {m : ℂ → ℕ}

theorem of_operator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (ht : IsTraceClass T) (hs : T.IsSymmetric) (hr : ‖T‖ ≤ R) :
    KPTracePowerValues R (fun k => operatorTrace (T ^ (k+1)))
      (fun z => if z = 0 then 0 else Module.finrank ℂ (eigenspace T.toLinearMap z)) := by
  constructor
  · intro z hz
    have he : HasEigenvalue T.toLinearMap z := by
      apply hasEigenvalue_iff.mpr
      intro h
      have hf : Module.finrank ℂ (eigenspace T.toLinearMap z) = 0 :=
        (congrArg (fun W : Submodule ℂ H => Module.finrank ℂ W) h).trans (finrank_bot ℂ H)
      exact hz (by simp [hf])
    exact ⟨hs.conj_eigenvalue_eq_self he,(hasEigenvalue_norm_le T he).trans hr⟩
  intro k
  have h := trace_power_hasSum T 1 ht hs k
  rw [one_mul] at h
  refine h.congr_fun fun z => ?_
  by_cases hz : z = 0
  · simp [hz]
  simp only [ite_eq_right hz]
  let W := eigenspace T.toLinearMap z
  have : CompleteSpace W := (ContinuousLinearMap.isClosed_eigenspace T z).completeSpace_coe
  have hc := hilbertSchmidtCompact H H T (isHilbertSchmidt_of_isTraceClass T ht)
  have : FiniteDimensional ℂ W := T.finite_dimensional_eigenspace hc z hz
  have he : eigenspaceTrace T z 1 = (Module.finrank ℂ W : ℂ) := by
    have hW : W.orthogonalProjectionOnto ∘L (1 : H →L[ℂ] H) ∘L W.subtypeL =
        ContinuousLinearMap.id ℂ W := by
      ext1 x
      simp
    change operatorTrace (W.orthogonalProjectionOnto ∘L (1 : H →L[ℂ] H) ∘L W.subtypeL) = _
    rw [hW, IsotypicTrace.operatorTrace_eq_linearMap_trace]
    exact LinearMap.trace_id ℂ W
  rw [he]

theorem exists_ne_zero (h : KPTracePowerValues R u m) {k : ℕ} (hk : u k ≠ 0) :
    ∃ z, z ≠ 0 ∧ m z ≠ 0 := by
  by_contra! hn
  apply hk
  refine (h.2 k).unique (hasSum_zero.congr_fun fun z => ?_)
  by_cases hz : z = 0
  · simp [hz]
  simp [hn z hz]

private theorem second (h : KPTracePowerValues R u m) (b : ℂ) :
    HasSum (fun z : ℂ => ‖b * ((m z : ℂ) * z ^ 2)‖) (‖b‖ * (u 1).re) := by
  refine ((Complex.hasSum_re (h.2 1)).mul_left ‖b‖).congr_fun fun z => ?_
  by_cases hz : m z = 0
  · simp [hz]
  have he : z ^ 2 = (Complex.normSq z : ℂ) := by
    rw [sq, ← Complex.mul_conj, (h.1 z hz).1]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.sq_norm]
  simp [show 1 + 1 = (2 : ℕ) by rfl, he]

variable {J : Type*} {v : J → ℕ → ℂ} {n : J → ℂ → ℕ}

private theorem absolute (hv : ∀ i, KPTracePowerValues R (v i) (n i))
    (b : J → ℂ) (hb : Summable fun i => b i * v i 1) :
    Summable (fun x : J × ℂ => b x.1 * ((n x.1 x.2 : ℂ) * x.2 ^ 2)) := by
  refine Summable.of_norm ?_
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun i => ((hv i).second (b i)).summable, ?_⟩
  refine hb.norm.of_nonneg_of_le (fun i => tsum_nonneg (fun _ => norm_nonneg _)) fun i => ?_
  rw [((hv i).second (b i)).tsum_eq, norm_mul]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (norm_nonneg _)

/-- In the comparison of all moments, each nonzero eigenvalue contributes its
multiplicities, even when the right side is indexed by an infinite family. -/
theorem isolate (hu : KPTracePowerValues R u m) (hv : ∀ i, KPTracePowerValues R (v i) (n i))
    (a : ℂ) (b : J → ℂ) (h : ∀ k, HasSum (fun i => b i * v i k) (a * u k))
    (z : ℂ) (hz : z ≠ 0) :
    HasSum (fun i => b i * (n i z : ℂ)) (a * (m z : ℂ)) := by
  let S := {w : ℂ | starRingEnd ℂ w = w ∧ ‖w‖ ≤ R}
  have hc : IsCompact S := by
    apply (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    · exact (isClosed_eq continuous_star continuous_id).inter (isClosed_le continuous_norm continuous_const)
    · intro w hw
      exact Metric.mem_closedBall.mpr (by simpa using hw.2)
  let F := fun x : J × ℂ => b x.1 * ((n x.1 x.2 : ℂ) * x.2 ^ 2)
  have hs : Summable F := absolute hv b (h 1).summable
  let c := fun w : ℂ => (∑' i, F (i,w)) - a * ((m w : ℂ) * w ^ 2)
  have hout (w : ℂ) (hw : w ∉ S) : c w = 0 := by
    have hn (i : J) : n i w = 0 := Classical.byContradiction fun h' => hw ((hv i).1 w h')
    have hm : m w = 0 := Classical.byContradiction fun h' => hw (hu.1 w h')
    simp [c, F, hn, hm]
  have hmom (k : ℕ) : HasSum (fun w : S => c w * (w : ℂ) ^ k) 0 := by
    let G := fun x : J × ℂ => F x * x.2 ^ k
    have hg : Summable G := by
      refine (hs.norm.mul_right (R ^ k)).of_norm_bounded fun x => ?_
      by_cases hx : n x.1 x.2 = 0
      · simp [G, F, hx]
      dsimp only [G]
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hv x.1).1 x.2 hx).2 k)
        (norm_nonneg _)
    have hrow (i : J) : HasSum (fun w => G (i,w)) (b i * v i (k+1)) := by
      refine (((hv i).2 (k+1)).mul_left (b i)).congr_fun fun w => ?_
      simp only [G,F, show k+1+1 = 2+k by omega, pow_add, mul_assoc]
    have htotal : HasSum G (a * u (k+1)) := by
      rw [← (hg.hasSum.prod_fiberwise hrow).unique (h (k+1))]
      exact hg.hasSum
    have hcol (w : ℂ) : HasSum (fun i => G (i,w)) ((∑' i, F (i,w)) * w ^ k) :=
      (hs.prod_symm.prod_factor w).hasSum.mul_right (w ^ k)
    have hrev : HasSum (fun x : ℂ × J => G x.swap) (a * u (k+1)) :=
      (Equiv.prodComm ℂ J).hasSum_iff.mpr htotal
    have he := (hrev.prod_fiberwise hcol).sub ((hu.2 (k+1)).mul_left a)
    rw [sub_self] at he
    apply (hasSum_subtype_iff_of_support_subset (f := fun w => c w * w ^ k) (s := S) ?_).mpr
    · exact he.congr_fun fun w => by
        simp only [c, sub_mul, show k+1+1 = 2+k by omega, pow_add, mul_assoc]
    · intro w hw
      exact Classical.byContradiction fun hn => hw (by simp only [hout w hn, zero_mul])
  have he : c z = 0 := by
    by_cases hS : z ∈ S
    · exact zero_of_moments hc (fun _ hw => hw.1) (fun w : S => c w) hmom ⟨z,hS⟩
    exact hout z hS
  have hsum : HasSum (fun i => F (i,z)) (a * ((m z : ℂ) * z ^ 2)) := by
    rw [← sub_eq_zero.mp he]
    exact (hs.prod_symm.prod_factor z).hasSum
  have hn := pow_ne_zero 2 hz
  have hdiv := hsum.div_const (z ^ 2)
  simp only [F, ← mul_assoc] at hdiv
  simpa only [mul_div_cancel_right₀ _ hn] using hdiv

/-- One spectral value works for the whole family of finite tests. The linear
multiplicity and the two normalizations are absorbed into one nonzero scalar. -/
theorem extract {X : Type*} (hu : KPTracePowerValues R u m)
    (hv : ∀ i, KPTracePowerValues R (v i) (n i)) {k : ℕ} (hk : u k ≠ 0)
    {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (A : X → ℂ) (B : X → J → ℂ)
    (h : ∀ x j, HasSum (fun i => q * (B x i * v i j)) (p * (A x * u j))) :
    ∃ (d : ℂ) (r : J → ℕ), d ≠ 0 ∧ ∀ x, HasSum (fun i => (r i : ℂ) * (d * B x i)) (A x) := by
  obtain ⟨z,hz,hm⟩ := hu.exists_ne_zero hk
  have hm' : (m z : ℂ) ≠ 0 := by exact_mod_cast hm
  have hn := mul_ne_zero hp hm'
  refine ⟨q / (p * (m z : ℂ)),fun i => n i z,div_ne_zero hq hn,?_⟩
  intro x
  have hs := hu.isolate hv (p * A x) (fun i => q * B x i)
    (fun j => by simpa only [mul_assoc] using h x j) z hz
  have he : p * A x * (m z : ℂ) / (p * (m z : ℂ)) = A x := by
    rw [mul_right_comm, mul_div_cancel_left₀ _ hn]
  have hd := hs.div_const (p * (m z : ℂ))
  rw [he] at hd
  exact hd.congr_fun fun i => by ring

end KPTracePowerValues
end Langlands.KazhdanPatterson
