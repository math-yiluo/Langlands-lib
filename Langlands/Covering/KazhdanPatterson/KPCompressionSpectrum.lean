import Langlands.Covering.KazhdanPatterson.KPCasselmanIntegralAssembly
import Langlands.Representation.Jacquet.IwahoriSquareIntegrableBound

/-! # The strict spectrum of a normalized compression from square integrability -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Jacquet
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace (G ⧸ Subgroup.center G)]
  (μ : Measure (G ⧸ Subgroup.center G)) (K : OpenSubgroup G) (a : G)

/-- The images of the double cosets of the powers of `a` have geometric volumes
on the quotient by the full center. -/
def HasGeometricCellVolumes (d : ℕ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ n : ℕ, μ (centralCell K (a ^ n)) = (d : ℝ≥0∞) ^ n * C

variable [BorelSpace (G ⧸ Subgroup.center G)] [μ.IsHaarMeasure]

/-- The Iwahori index is the volume ratio of successive cells. -/
theorem hasGeometricCellVolumes_of_weakContraction (hK : IsCompact (K : Set G))
    {N M O : Subgroup G} (hN : IsClosed (N : Set G))
    (hfactor : ∀ k ∈ K, ∃ l ∈ K.toSubgroup ⊓ O, ∃ m ∈ K.toSubgroup ⊓ M,
      ∃ u ∈ K.toSubgroup ⊓ N, k = l * m * u)
    (hunique : ∀ l ∈ O, ∀ m ∈ M, ∀ u ∈ N, ∀ l' ∈ O, ∀ m' ∈ M, ∀ u' ∈ N,
      l * m * u = l' * m' * u' → l = l' ∧ m = m' ∧ u = u')
    (hZ : Subgroup.center G ≤ M) (hMN : M ≤ Subgroup.normalizer (N : Set G))
    (hMO : M ≤ Subgroup.normalizer (O : Set G)) (hc : ∀ m ∈ M, m * a = a * m)
    (ha : IsWeakIwahoriContraction K N M O a) :
    HasGeometricCellVolumes μ K a (iwahoriIndex K N a) := by
  have ho : IsOpen (QuotientGroup.mk '' (K : Set G) : Set (G ⧸ Subgroup.center G)) :=
    QuotientGroup.isOpenMap_coe _ K.isOpen
  refine ⟨μ (QuotientGroup.mk '' (K : Set G)),
    (ho.measure_pos μ ⟨_, Set.mem_image_of_mem _ K.one_mem⟩).ne',
    ((hK.image continuous_quotient_mk').measure_lt_top).ne, fun n => ?_⟩
  have he : iwahoriIndex K N (a ^ n) = iwahoriIndex K N a ^ n := by
    induction n with
    | zero =>
      have h1 : conjRadicalPiece K N 1 = K.toSubgroup ⊓ N := by
        ext x
        simp [mem_conjRadicalPiece]
      simp [iwahoriIndex, h1]
    | succ n ih => rw [pow_succ', iwahoriIndex_mul ha (ha.pow n), ih, pow_succ]
  rw [measure_centralCell μ hfactor hunique hZ hMN hMO
    (fun m hm => (Commute.pow_right (hc m hm) n).eq) hK hN (ha.pow n), he, Nat.cast_pow]

/-- Geometric growth of the cells forces every eigenvalue of the compression,
scaled by a square root of the growth ratio, into the open unit disk. -/
theorem hasStrictLocalSpectrum_of_geometricCellVolumes {d : ℕ} (hd : 1 < d)
    (hvol : HasGeometricCellVolumes μ K a d) (hK : IsCompact (K : Set G))
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (hπ : IsSquareIntegrableModCenter π μ)
    (hpow : ∀ n : ℕ, compressedAction π hπ.1.1 K hK (a ^ n) =
      compressedAction π hπ.1.1 K hK a ^ n) (q : ℂˣ) (hq : ‖(q : ℂ)‖ ^ 2 = (d : ℝ)) :
    HasStrictLocalSpectrum ((q : ℂ) • compressedAction π hπ.1.1 K hK a) := by
  obtain ⟨C, hC, hCt, hV⟩ := hvol
  have hdj : Pairwise (Function.onFun Disjoint fun n : ℕ => centralCell K (a ^ n)) := by
    intro i j hij
    by_contra h
    have he := congrArg μ (centralCell_eq_of_not_disjoint h)
    rw [hV, hV] at he
    have hp : (d : ℝ≥0∞) ^ i = (d : ℝ≥0∞) ^ j := (ENNReal.mul_left_inj hC hCt).mp he
    exact hij (Nat.pow_right_injective hd (by exact_mod_cast hp))
  let A := compressedAction π hπ.1.1 K hK a
  let T := (q : ℂ) • A
  have := hπ.1.2 K
  intro v
  refine ⟨T.charpoly, T.charpoly_monic, ?_, by rw [LinearMap.aeval_self_charpoly]; rfl⟩
  intro z hz
  obtain ⟨x, hx⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mpr hz).exists_hasEigenvector
  have he : (q : ℂ) • A x = z • x := Module.End.mem_eigenspace_iff.mp hx.1
  let w := (q : ℂ)⁻¹ * z
  have hw : A x = w • x := by
    unfold w
    rw [mul_smul, ← he, inv_smul_smul₀ q.ne_zero]
  obtain ⟨ℓ, hℓx, hℓK, hcoef⟩ := exists_eigen_coefficient_of_compressedAction_eigenvector
    π hπ.1.1 K hK a hpow w x hx.2 hw
  obtain ⟨c, hc⟩ := hπ.2
  have hb := weight_mul_enorm_sq_lt_one_of_memLp_cells μ π c K (fun n => a ^ n) d C hC hdj
    (fun n => (hV n).symm.le) x ℓ.val hℓK w (ℓ.val x) hℓx hcoef (hc ℓ x)
  have hb' : (d : ℝ) * ‖w‖ ^ 2 < 1 := by
    apply ENNReal.ofReal_lt_one.mp
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact hb
  rw [← hq, ← mul_pow, ← norm_mul, show (q : ℂ) * w = z from mul_inv_cancel_left₀ q.ne_zero z] at hb'
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp hb'

end Langlands.KazhdanPatterson
