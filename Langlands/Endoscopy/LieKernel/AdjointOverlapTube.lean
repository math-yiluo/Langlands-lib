import Langlands.Endoscopy.LieKernel.AdjointOverlapDirection
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Shrinking clopen sets around the singular locus -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.AdjointOverlap

open Filter _root_.Topology Metric

universe u v w

section Polynomial

variable {F : Type u} [NormedField F] {ι' : Type w}

/-- A continuous divided difference in an arbitrary direction, valid also at `t = 0`. -/
theorem divided_difference (p : MvPolynomial ι' F) :
    ∃ D : F × (ι' → F) × (ι' → F) → F, Continuous D ∧
      ∀ (t : F) (x y : ι' → F), MvPolynomial.eval (x + t • y) p - MvPolynomial.eval x p =
        t * D (t, x, y) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨fun _ => 0, continuous_const, by simp⟩
  | add p q hp hq =>
    obtain ⟨D, hD, hd⟩ := hp
    obtain ⟨E, hE, he⟩ := hq
    refine ⟨fun w => D w + E w, hD.add hE, fun t x y => ?_⟩
    rw [MvPolynomial.eval_add, MvPolynomial.eval_add, mul_add, ← hd, ← he]
    ring
  | mul_X p i hp =>
    obtain ⟨D, hD, hd⟩ := hp
    refine ⟨fun w => D w * (w.2.1 i + w.1 * w.2.2 i) + MvPolynomial.eval w.2.1 p * w.2.2 i,
      ?_, fun t x y => ?_⟩
    · have h : Continuous fun w : F × (ι' → F) × (ι' → F) => MvPolynomial.eval w.2.1 p :=
        p.continuous_eval.comp continuous_snd.fst
      fun_prop
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x i + t * y i) * hd t x y

variable {V : Type v} [AddCommGroup V] [Module F V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul F V]

/-- The cosets of `a^n M` meeting the zero locus. -/
def tube (f : V → F) (M : AddSubgroup V) (a : F) (n : ℕ) : Set V :=
  {z | ∃ v ∈ M, f (z + a ^ n • v) = 0}

omit [IsTopologicalAddGroup V] [ContinuousSMul F V] [TopologicalSpace V] in
theorem mem_tube_add (f : V → F) (M : AddSubgroup V) (a : F) (n : ℕ) (z v : V) (hv : v ∈ M) :
    z + a ^ n • v ∈ tube f M a n ↔ z ∈ tube f M a n := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨v + w, M.add_mem hv hw, by rwa [smul_add, ← add_assoc]⟩
  · rintro ⟨w, hw, he⟩
    exact ⟨w - v, M.sub_mem hw hv, by rwa [add_assoc, ← smul_add, add_sub_cancel]⟩

theorem clopen_tube (f : V → F) {M : AddSubgroup V} (ho : IsOpen (M : Set V))
    {a : F} (ha : a ≠ 0) (n : ℕ) : IsClopen (tube f M a n) := by
  have h (z : V) : ∀ᶠ y in 𝓝 z, y ∈ tube f M a n ↔ z ∈ tube f M a n := by
    have hc : Continuous (fun y => (a ^ n)⁻¹ • (y - z)) := by fun_prop
    have h0 : (a ^ n)⁻¹ • (z - z) ∈ M := by simp
    filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds h0)] with y hy
    simpa only [smul_inv_smul₀ (pow_ne_zero n ha), add_sub_cancel] using
      mem_tube_add f M a n z ((a ^ n)⁻¹ • (y - z)) hy
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_), isOpen_iff_mem_nhds.mpr ?_⟩
  · exact fun z hz => (h z).mono fun _ he hy => hz (he.mp hy)
  · exact fun z hz => (h z).mono fun _ he => he.mpr hz

omit [IsTopologicalAddGroup V] [ContinuousSMul F V] in
/-- Uniform decay on any fixed compact set. -/
theorem tube_bound [ProperSpace F] (p : MvPolynomial ι' F) (e : V →ₗ[F] (ι' → F))
    (he : Continuous e) {M : AddSubgroup V} (hM : IsCompact (M : Set V))
    {a : F} (ha : ‖a‖ < 1) {B : Set V} (hB : IsCompact B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ z ∈ B, z ∈ tube (fun z => MvPolynomial.eval (e z) p) M a n →
      ‖MvPolynomial.eval (e z) p‖ ≤ C * ‖a‖ ^ n := by
  obtain ⟨D, hD, hd⟩ := divided_difference p
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : F) 1).prod
    ((hB.image he).prod (hM.image he))).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, ?_⟩
  rintro n z hz ⟨v, hv, hvz⟩
  have ht : a ^ n ∈ closedBall (0 : F) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_pow]
    exact pow_le_one₀ (norm_nonneg a) ha.le
  have hb := hC (a ^ n, e z, e v) ⟨ht, ⟨z, hz, rfl⟩, ⟨v, hv, rfl⟩⟩
  change MvPolynomial.eval (e (z + a ^ n • v)) p = 0 at hvz
  rw [map_add, map_smul] at hvz
  have h := congrArg norm (hd (a ^ n) (e z) (e v))
  rw [hvz, zero_sub, norm_neg, norm_mul, norm_pow, mul_comm] at h
  rw [h]
  exact mul_le_mul_of_nonneg_right (hb.trans (le_max_right _ _)) (by positivity)

end Polynomial

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- In linear coordinates the coefficient is a homogeneous polynomial. -/
theorem coeff_polynomial {ι' : Type w} [Fintype ι'] (e : Space G ≃ₗ[F] (ι' → F)) :
    ∃ (p : MvPolynomial ι' F) (d : ℕ), p.IsHomogeneous d ∧
      coeff (G := G) = fun z => MvPolynomial.eval (e z) p := by
  classical
  let A := (LieAlgebra.ad F (Space G) : Space G →ₗ[F] Module.End F (Space G))
  let b := (Pi.basisFun F ι').map e.symm
  let i := RegularGeneric.adMinTrailingDegree F (Space G)
  have hi : i ≤ Module.finrank F (Space G) :=
    (RegularGeneric.adMinTrailingDegree_le_finrank (K := F) (0 : Space G)).trans
      (Submodule.finrank_le _)
  refine ⟨(LinearMap.polyCharpoly A b).coeff i, Module.finrank F (Space G) - i,
    LinearMap.polyCharpoly_coeff_isHomogeneous A b i _ (Nat.add_sub_of_le hi), ?_⟩
  funext z
  have hb : (b.repr z : ι' → F) = e z := by
    funext j
    exact Pi.basisFun_repr F ι' (e z) j
  rw [← hb, LinearMap.polyCharpoly_coeff_eval]
  rfl

/-- Nonvanishing of the chosen coefficient detects only regular points. -/
theorem regular_of_coeff [CharZero F] (hG : IsConnectedReductive G) {z : Space G} (hz : coeff z ≠ 0) :
    Regular G z := by
  obtain ⟨T, hT, j, hj, ⟨v, rfl⟩, hker, hgen⟩ :=
    RegularGeneric.exists_maximalTorus_of_coeff_ne_zero hG z hz
  refine ⟨RegularGeneric.lieDiscriminant_ne_zero _ (hgen.trans hker.symm).le, T, j, hj, ?_⟩
  apply RegularCartan.centralizer_eq (SeparableClosure F) hG j hj v.toMul
  apply RegularGeneric.rootValue_ne_zero_of_elementCentralizerLie (SeparableClosure F) hG j hj v.toMul
  exact ((RegularGeneric.elementCentralizerLie_eq_ker (Lie.targetMapLinear j F v)).trans hker).le

end Langlands.Endoscopy.LieKernel.AdjointOverlap
