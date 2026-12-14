import Langlands.Representation.Hecke.CornerSimpleTraces
import Langlands.Representation.Hecke.UnimodularStar
import Langlands.Representation.Hecke.LevelHeckePrimeReduction
import Langlands.RingTheory.CountableResolvent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Separation of the level algebra by bounded matrices -/

noncomputable section

namespace Langlands.Hecke.LevelCorner

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis Shimura Shimura.LevelHecke

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

local notation "B" => HeckeAlgebra.Corner μ K hK

/-- Squared integral norm of an element of the Haar corner. -/
def squareMass (a : B) : ℝ := ∫ g, Complex.normSq (a g) ∂μ

theorem mul_star_apply_one (a : B) : (a * star a) (1 : G) = (squareMass μ K hK a : ℂ) := by
  rw [HeckeAlgebra.Corner.mul_apply, squareMass, ← integral_complex_ofReal]
  simp only [HeckeAlgebra.Corner.star_apply, mul_one, inv_inv, Complex.mul_conj]

theorem eq_zero_of_mul_star {a : B} (h : a * star a = 0) : a = 0 := by
  have hz : squareMass μ K hK a = 0 := by
    apply Complex.ofReal_injective
    rw [← mul_star_apply_one, h, Complex.ofReal_zero]
    rfl
  let f := Character.cornerTestFunction μ K hK a
  have hc : Continuous (fun x => Complex.normSq (f x)) := Complex.continuous_normSq.comp f.continuous
  have hk : HasCompactSupport (fun x => Complex.normSq (f x)) :=
    f.hasCompactSupport.comp_left (g := Complex.normSq) (by simp)
  apply Subtype.ext
  apply (HeckeAlgebra.toTestFunction μ).injective
  ext x
  change f x = 0
  by_contra hn
  have hp := integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (μ := μ) hk) (fun _ => Complex.normSq_nonneg _)
    (x := x) (by simpa using hn)
  exact hp.ne' hz

variable [μ.IsMulRightInvariant] [μ.IsInvInvariant]

theorem eq_zero_of_selfAdjoint_nilpotent {a : B} (ha : IsSelfAdjoint a) (hn : IsNilpotent a) :
    a = 0 := by
  have aux (n : ℕ) (h : a ^ (2 ^ n) = 0) : a = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      apply ih
      apply eq_zero_of_mul_star
      rw [(ha.pow _).star_eq, ← sq, ← pow_mul, ← pow_succ]
      exact h
  obtain ⟨n, hn⟩ := hn
  exact aux n (pow_eq_zero_of_le (Nat.lt_two_pow_self (n := n)).le hn)

theorem matrixSeparation [SecondCountableTopology G] (L : CompactOpenLevel G) {d : ℕ}
    (h : SimpleModuleRankBound ℂ (HeckeAlgebra.Corner μ L.openSubgroup L.isCompact) d) :
    MatrixSeparation L d := by
  intro a ha
  let e := algEquiv μ L.openSubgroup L.isCompact
  have hr := e.toLinearEquiv.rank_eq.symm.le.trans (level_rank_le_aleph0 ℂ L)
  have hj : e a * star (e a) ∈ Ring.jacobson _ := by
    apply h.mem_jacobson
    intro m hm φ
    have he : φ (e a) = 0 := ha m hm (φ.comp e.toAlgHom)
    rw [map_mul, he, zero_mul]
  have : Uncountable ℂ := Set.not_countable_univ_iff.mp not_countable_complex
  have hn := isNilpotent_of_mem_jacobson hr hj
  apply e.injective
  rw [map_zero]
  exact eq_zero_of_mul_star _ _ _
    (eq_zero_of_selfAdjoint_nilpotent _ _ _ (IsSelfAdjoint.mul_star_self _) hn)

/-- Realize a test at a separating level whenever the simple corner modules
have uniformly bounded ranks at each fixed level. -/
theorem exists_separatingLevel [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G]
    (hr : ∀ L : CompactOpenLevel G, ∃ d : ℕ,
      SimpleModuleRankBound ℂ (HeckeAlgebra.Corner μ L.openSubgroup L.isCompact) d)
    (f : SchwartzBruhat G) :
    ∃ (L : CompactOpenLevel G) (a : LevelHeckeAlgebra ℂ L.subgroup) (d : ℕ),
      (∀ g, toCorner μ L.openSubgroup L.isCompact a g = f g) ∧ MatrixSeparation L d := by
  obtain ⟨K, _, hc, h⟩ := TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  let L : CompactOpenLevel G := ⟨K, hc⟩
  let b : HeckeAlgebra.Corner μ K hc := ⟨(HeckeAlgebra.toTestFunction μ).symm f, h f (by simp)⟩
  obtain ⟨a, ha⟩ := toCorner_surjective μ K hc b
  obtain ⟨d, hd⟩ := hr L
  refine ⟨L, a, d, ?_, matrixSeparation μ L hd⟩
  intro g
  change toCorner μ K hc a g = f g
  rw [ha]
  rfl

end Langlands.Hecke.LevelCorner
