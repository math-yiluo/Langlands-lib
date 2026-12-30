import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Parameters

/-! # Compact families of eigenvalues over an algebraic closure -/
noncomputable section
universe u v
open Filter Topology Polynomial Matrix MulOpposite
namespace Langlands.Endoscopy.SimultaneousTransfer.CompactSpectrum

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K : Type u} [NormedField K] {T : Type v} [TopologicalSpace T]

private theorem small_relative_ball {b : K} {U : Set K} (hu : IsOpen U) (hb : b ∈ U) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ a : K, ‖a - b‖ < r * max ‖a‖ 1 → a ∈ U := by
  obtain ⟨δ, hd, sub⟩ := Metric.isOpen_iff.mp hu b hb
  have h : ∀ᶠ r : ℝ in 𝓝 0, r * (2 * (‖b‖ + 1)) < δ := by
    exact (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hd))
  filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num), h] with r hr hδ
  intro a ha
  have h1 : (1 : ℝ) ≤ max ‖a‖ 1 := le_max_right _ _
  have h2 : max ‖a‖ 1 ≤ ‖a - b‖ + ‖b‖ + 1 := by
    apply max_le
    · linarith [norm_le_norm_sub_add a b]
    · linarith [norm_nonneg (a - b), norm_nonneg b]
  have hp : 0 < r := pos_of_mul_pos_left ((norm_nonneg _).trans_lt ha) (by linarith)
  have h3 : max ‖a‖ 1 ≤ 2 * (‖b‖ + 1) := by
    linarith [mul_le_mul_of_nonneg_right hr.le (show 0 ≤ max ‖a‖ 1 by linarith)]
  apply sub
  rw [Metric.mem_ball, dist_eq_norm]
  exact ha.trans_le ((mul_le_mul_of_nonneg_left h3 hp.le).trans hδ.le)

variable [IsAlgClosed K]

/-- A family of monic polynomials of fixed degree, with continuous coefficients. -/
structure Family (T : Type v) [TopologicalSpace T] (K : Type u) [NormedField K] where
  p : T → Polynomial K
  n : ℕ
  monic : ∀ t, (p t).Monic
  degree : ∀ t, (p t).natDegree = n
  coeff : ∀ i, Continuous fun t => (p t).coeff i

namespace Family
variable (P : Family T K)

def roots (x : T) : Set K := {a | (P.p x).eval a = 0}

omit [IsAlgClosed K] in
theorem finite (x : T) : (P.roots x).Finite := by
  classical
  exact (P.p x).roots.toFinset.finite_toSet.subset fun a ha =>
    Multiset.mem_toFinset.mpr ((mem_roots (P.monic x).ne_zero).mpr ha)

/-- Roots of nearby polynomials remain in any given open neighborhood of
all the roots at the center, even when the field is not locally compact. -/
theorem near (x : T) {U : Set K} (hu : IsOpen U) (hx : P.roots x ⊆ U) :
    ∀ᶠ y in 𝓝 x, P.roots y ⊆ U := by
  by_cases hn : P.n = 0
  · refine Eventually.of_forall fun y a ha => ?_
    change (P.p y).eval a = 0 at ha
    simp [eq_one_of_monic_natDegree_zero (P.monic y) ((P.degree y).trans hn)] at ha
  let R (e : ℝ) := (((P.n : ℝ) + 1) * e) ^ (P.n : ℝ)⁻¹
  have hn' : 0 < (P.n : ℝ)⁻¹ := by positivity
  have ht : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous R := (continuous_const.mul continuous_id).rpow_const
      (fun _ => Or.inr hn'.le)
    have h0 : R 0 = 0 := by simp [R, Real.zero_rpow hn'.ne']
    have h : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 (R 0)) := hc.continuousWithinAt
    rwa [h0] at h
  have hh : ∀ᶠ r : ℝ in 𝓝 0, ∀ b ∈ P.roots x, ∀ a : K,
      ‖a - b‖ < r * max ‖a‖ 1 → a ∈ U :=
    (eventually_all_finite (P.finite x)).mpr fun _ hb => small_relative_ball hu (hx hb)
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, small⟩ := (pos.and (ht.eventually hh)).exists
  have he' : 0 < e := he
  have hc : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range (P.n + 1), ‖(P.p x).coeff i - (P.p y).coeff i‖ < e := by
    apply (eventually_all_finset _).mpr
    intro i _
    exact (continuous_const.sub (P.coeff i)).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using he'))
  filter_upwards [hc] with y hy
  intro a ha
  have bound (i : ℕ) : ‖(P.p x).coeff i - (P.p y).coeff i‖ < e := by
    by_cases hi : i < P.n + 1
    · exact hy i (Finset.mem_range.mpr hi)
    have h : P.n < i := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((P.degree x).trans_lt h),
      coeff_eq_zero_of_natDegree_lt ((P.degree y).trans_lt h), sub_zero, norm_zero]
    exact he'
  obtain ⟨b, hb, hab⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt he' ha
    (P.monic y) (P.monic x) ((P.degree x).trans (P.degree y).symm) bound (IsAlgClosed.splits _)
  rw [P.degree y] at hab
  exact small b ((mem_roots (P.monic x).ne_zero).mp hb) a hab

/-- The union of the spectra over a compact parameter set is compact. -/
theorem compact {S : Set T} (hs : IsCompact S) : IsCompact (⋃ x ∈ S, P.roots x) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro I U hu cover
  choose s sub using fun x (hx : x ∈ S) => (P.finite x).isCompact.elim_finite_subcover U hu
    ((Set.subset_biUnion_of_mem hx).trans cover)
  obtain ⟨t, ht⟩ := hs.elim_nhds_subcover'
    (fun x hx => {y | P.roots y ⊆ ⋃ i ∈ s x hx, U i})
    (fun x hx => P.near x (isOpen_biUnion fun i _ => hu i) (sub x hx))
  refine ⟨t.biUnion (fun x => s x x.property), ?_⟩
  intro a ha
  obtain ⟨y, hy, he⟩ := Set.mem_iUnion₂.mp ha
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (ht hy)
  obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp (hxy he)
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨x, hx, hi⟩, hi'⟩

end Family

theorem compact_pow {S : Set K} (hs : IsCompact S) {m : ℕ} (hm : 0 < m) :
    IsCompact ((fun a : K => a ^ m) ⁻¹' S) := by
  let P : Family K K :=
    { p := fun y => X ^ m - C y
      n := m
      monic := fun y => monic_X_pow_sub_C y hm.ne'
      degree := fun y => natDegree_X_pow_sub_C
      coeff := by
        intro i
        simp only [coeff_sub, coeff_C]
        split_ifs
        · exact continuous_const.sub continuous_id
        · exact continuous_const }
  have h : (fun a : K => a ^ m) ⁻¹' S = ⋃ y ∈ S, P.roots y := by
    ext a
    simp [P, Family.roots, sub_eq_zero]
  rw [h]
  exact P.compact hs

variable {n : ℕ}

def characteristic (n : ℕ) (K : Type u) [NormedField K] : Family (GL (Fin n) K) K where
  p A := A.val.charpoly
  n := n
  monic A := A.val.charpoly_monic
  degree A := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  coeff i := Langlands.BaseChange.SigmaLiftCharacterIdentity.continuous_charpoly_coefficient i

private theorem diagonal_val {S : Set (GL (Fin n) K)} (hs : IsCompact S) {m : ℕ} (hm : 0 < m) :
    ∃ L : Set (Matrix (Fin n) (Fin n) K), IsCompact L ∧
      ∀ A : GL (Fin n) K, A.val.IsDiag → ∀ g : GL (Fin n) K, g⁻¹ * A ^ m * g ∈ S → A.val ∈ L := by
  let P := characteristic n K
  let V := (fun a : K => a ^ m) ⁻¹' ⋃ B ∈ S, P.roots B
  have hv : IsCompact V := compact_pow (P.compact hs) hm
  have hd : Continuous (diagonal : (Fin n → K) → Matrix (Fin n) (Fin n) K) :=
    continuous_id.matrix_diagonal
  refine ⟨_, (isCompact_univ_pi (fun _ : Fin n => hv)).image hd, fun A ha g hg =>
    ⟨A.val.diag, ?_, ha.diagonal_diag⟩⟩
  intro i _
  refine Set.mem_iUnion₂.mpr ⟨_, hg, ?_⟩
  change ((g⁻¹ * A ^ m * g).val.charpoly).eval (A.val.diag i ^ m) = 0
  have he : A.val ^ m = diagonal (A.val.diag ^ m) := by rw [← diagonal_pow, ha.diagonal_diag]
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj',
    Units.val_pow_eq_pow_val, he, charpoly_diagonal, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- A compact bound on an arbitrary conjugate of a positive power gives a compact
bound on the original diagonal matrix, uniformly in the conjugating matrix. -/
theorem diagonal_power {S : Set (GL (Fin n) K)} (hs : IsCompact S) {m : ℕ} (hm : 0 < m) :
    ∃ L : Set (GL (Fin n) K), IsCompact L ∧ ∀ A : GL (Fin n) K, A.val.IsDiag →
      (A⁻¹).val.IsDiag → ∀ g : GL (Fin n) K, g⁻¹ * A ^ m * g ∈ S → A ∈ L := by
  obtain ⟨U, hu, hU⟩ := diagonal_val hs hm
  obtain ⟨V, hv, hV⟩ := diagonal_val (hs.image continuous_inv) hm
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hu.prod (hv.image opHomeomorph.continuous)), ?_⟩
  intro A ha hb g hg
  exact ⟨hU _ ha g hg, _, hV _ hb g ⟨_, hg, by simp [mul_assoc]⟩, rfl⟩

end Langlands.Endoscopy.SimultaneousTransfer.CompactSpectrum
