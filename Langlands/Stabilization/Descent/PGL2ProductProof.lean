import Langlands.Stabilization.Descent.PGL2Product
import Langlands.Stabilization.Descent.PGL2InvolutionProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMass
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # Compatible local measures and the product germ at the projective involution -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Langlands.QuotientIntegration Matrix MeasureTheory Filter Topology
open scoped Topology Matrix.Norms.Operator

namespace PGL2Involution

variable {k : Type} [NontriviallyNormedField k]

private theorem upstairs_comm [CharZero k] (x y : upstairs k) : x * y = y * x := by
  have form := (pgl2Involution k).2.2.1
  obtain ⟨a, b, hx⟩ := (form x.val).mp x.property
  obtain ⟨c, d, hy⟩ := (form y.val).mp y.property
  apply Subtype.ext
  apply Units.ext
  change x.val.val * y.val.val = y.val.val * x.val.val
  rw [hx, hy]
  simp
  and_intros <;> ring

/-- The quotient measure uses the centralizer of the matrix upstairs. -/
private theorem measures_nonempty (k : Type) [NontriviallyNormedField k] [CharZero k]
    [ProperSpace k] : Nonempty (Measures k) := by
  let A := Matrix (Fin 2) (Fin 2) k
  have : CompleteSpace A := FiniteDimensional.complete k _
  have : LocallyCompactSpace A := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → k))
  have : SecondCountableTopology A :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → k))
  have hv : IsOpenEmbedding (Units.val : GL2 k → A) := Units.isOpenEmbedding_val
  have : LocallyCompactSpace (GL2 k) := hv.locallyCompactSpace
  have : SecondCountableTopology (GL2 k) := hv.isInducing.secondCountableTopology
  have hc : IsClosed (upstairs k : Set (GL2 k)) := Set.isClosed_centralizer {M k}
  have : LocallyCompactSpace (upstairs k) := hc.locallyCompactSpace
  let := borel kˣ
  let := borel (GL2 k)
  let := borel (upstairs k)
  let := borel (Q k)
  have : BorelSpace kˣ := ⟨rfl⟩
  have : BorelSpace (GL2 k) := ⟨rfl⟩
  have : BorelSpace (upstairs k) := ⟨rfl⟩
  have : BorelSpace (Q k) := ⟨rfl⟩
  let dg : Measure (GL2 k) := Measure.haar
  let dt : Measure (upstairs k) := Measure.haar
  have hg : dg.IsMulRightInvariant := BaseChange.generalLinear_haar_rightInvariant k 2 dg
  have ht : dt.IsMulRightInvariant := by
    refine ⟨fun y => ?_⟩
    rw [show (fun x => x * y) = (fun x => y * x) from funext fun x => upstairs_comm x y,
      map_mul_left_eq_self]
  obtain ⟨ν, hν⟩ := compatibleMeasureExists (upstairs k) hc dg dt
  have : ν.Regular := hν.regular
  exact ⟨⟨Measure.haar, ν, inferInstance, hν.isOpenPosMeasure, inferInstance,
    ⟨dg, dt, inferInstance, hg, inferInstance, ht, hν⟩⟩⟩

/-- Extract all evaluations from the same three witnesses chosen by `tests`. -/
private theorem local_values {smooth : (GL2 k → ℝ) → Prop} (h : LocalGerm k smooth)
    (m : Measures k) :
    0 < neutralIntegral h m ∧ scalarIntegral h m = neutralIntegral h m ∧
    rootD k 0 * (tests h m).2.2 0 = ‖(2 : k)‖ * neutralIntegral h m ∧
    ContinuousAt (fun t => rootD k t * (tests h m).2.2 t) 0 := by
  let := borel kˣ
  let := borel (Q k)
  have := m.haar
  have := m.positive
  have := m.finite
  obtain ⟨_, _, _, _, _, _, _, _, hpos, hev, _, hlim⟩ :=
    (h m.dc m.ν).choose_spec.choose_spec.choose_spec
  obtain ⟨h0, _, _, _, hs, hn⟩ := hev.self_of_nhds
  have he : nearby k 0 h0 = M k := Units.ext rfl
  simp only [orbit, he] at hs hn
  change scalarIntegral h m = (tests h m).2.2 0 at hs
  change neutralIntegral h m = (tests h m).2.2 0 at hn
  have hd : rootD k 0 = ‖(2 : k)‖ := by
    simp [rootD, show (4 : k) = 2 ^ 2 by norm_num, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  rw [hn, hd]
  refine ⟨hpos, hs, rfl, ?_⟩
  simp only [ContinuousAt, hd]
  exact hlim

private theorem two_product {S : Finset Primes} (hS : (⟨2, Nat.prime_two⟩ : Primes) ∈ S) :
    ‖(2 : ℝ)‖ * ∏ p : ↥S, ‖(2 : FieldAt p.val)‖ = 1 := by
  let two : ↥S := ⟨⟨2, Nat.prime_two⟩, hS⟩
  rw [Finset.prod_eq_single_of_mem two (Finset.mem_univ _)]
  · have he : ‖(2 : FieldAt two.val)‖ = (2 : ℝ)⁻¹ := by
      have ht := Padic.norm_p (p := two.val.val)
      norm_num [two] at ht ⊢
      exact ht
    rw [he]
    norm_num
  · intro p _ hp
    have hn : p.val.val ≠ 2 := fun he => hp (Subtype.ext (Subtype.ext he))
    have ho := (Nat.coprime_primes p.val.property Nat.prime_two).mpr hn
    simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff.mpr ho)

end PGL2Involution

open PGL2Involution

/-- The scalar and neutral products coincide, and the regular product tends to
that same positive value for every choice of the compatible measures. -/
theorem pgl2Product : PGL2ProductStatement := by
  intro h S hS
  refine ⟨⟨⟨Classical.choice (measures_nonempty ℝ),
    fun p => Classical.choice (measures_nonempty (FieldAt p.val))⟩⟩, ?_⟩
  intro m
  have hr := local_values h.1.2 m.real
  have hp (p : ↥S) := local_values (h.2 p.val.val).2 (m.padic p)
  have hd := two_product hS
  have he : regular h m 0 = orbital h m := by
    simp only [regular, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, hr.2.2.1,
      fun p => (hp p).2.2.1, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm, hd, one_mul]
    rfl
  refine ⟨mul_pos hr.1 (Finset.prod_pos fun p _ => (hp p).1), ?_, hd, he, ?_⟩
  · exact congrArg₂ (· * ·) hr.2.1 (Finset.prod_congr rfl fun p _ => (hp p).2.1)
  · rw [← he]
    change ContinuousAt (regular h m) 0
    unfold regular
    apply ContinuousAt.mul
    · have hf : ContinuousAt (fun t : Chart S => t.1) 0 := continuous_fst.continuousAt
      exact hr.2.2.2.comp_of_eq hf rfl
    · apply tendsto_finsetProd
      intro p _
      have hf : ContinuousAt (fun t : Chart S => t.2 p) 0 := by fun_prop
      exact (hp p).2.2.2.comp_of_eq hf rfl

end Langlands.Stabilization.Descent
