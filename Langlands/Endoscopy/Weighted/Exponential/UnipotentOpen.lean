import Langlands.Endoscopy.Weighted.TwistedJordan
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units

/-! # Openness of the topologically unipotent locus -/

noncomputable section

universe u
open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.Endoscopy.Weighted.ToralDensity

open GroupScheme Langlands.AlgebraicGeometry.PointTopology

variable {p : ℕ}

private def PowLimit {A : Type*} [Monoid A] [TopologicalSpace A] (p : ℕ) (x : A) : Prop :=
  Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (𝓝 1)

/-- Near one, raising to the power `p` reduces the distance to one by a uniform factor. -/
private theorem eventual_pow {A : Type*} [NormedRing A] (hp : ‖(p : A)‖ < 1) :
    ∀ᶠ x : A in 𝓝 1, PowLimit p x := by
  obtain ⟨q, hq, hq'⟩ := exists_between hp
  have hq0 := (norm_nonneg _).trans hq.le
  let f (x : A) := ∑ i ∈ Finset.range p, x ^ i
  have hc : Continuous f := continuous_finsetSum _ fun _ _ => continuous_id.pow _
  have h1 : ‖f 1‖ < q := by simpa [f] using hq
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hc.norm.continuousAt.eventually
    (gt_mem_nhds h1))
  filter_upwards [Metric.ball_mem_nhds (1 : A) hr] with x hx
  have hb (n : ℕ) : dist (x ^ (p ^ n)) 1 ≤ q ^ n * dist x 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : dist (x ^ (p ^ n)) 1 < r :=
        lt_of_le_of_lt (ih.trans (mul_le_of_le_one_left dist_nonneg
          (pow_le_one₀ hq0 hq'.le))) (Metric.mem_ball.mp hx)
      have hs : ‖f (x ^ (p ^ n))‖ < q := hball (Metric.mem_ball.mpr hlt)
      rw [pow_succ p, pow_mul, dist_eq_norm, ← geom_sum_mul, pow_succ' q, mul_assoc]
      rw [dist_eq_norm] at ih
      exact (norm_mul_le _ _).trans (mul_le_mul hs.le ih (norm_nonneg _) hq0)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hb (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq').mul_const (dist x 1))

private theorem isOpen_pow {A : Type*} [NormedRing A] (hp : ‖(p : A)‖ < 1) :
    IsOpen {x : A | PowLimit p x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (𝓝 1) := hx
  have hU : {y : A | PowLimit p y} ∈ 𝓝 (1 : A) := eventual_pow hp
  obtain ⟨k, hk⟩ := (h.eventually (eventually_mem_set.mpr (interior_mem_nhds.mpr hU))).exists
  have hc : Continuous (fun y : A => y ^ (p ^ k)) := continuous_id.pow _
  filter_upwards [hc.continuousAt (mem_interior_iff_mem_nhds.mp hk)] with y hy
  unfold PowLimit
  apply (tendsto_add_atTop_iff_nat k).mp
  simp only [pow_add, mul_comm (p ^ _) (p ^ k), pow_mul]
  exact hy

private theorem embedding_val (A : Type*) [NormedRing A] [CompleteSpace A] :
    IsEmbedding (Units.val : Aˣ → A) := Units.isOpenEmbedding_val.isEmbedding

variable {F : Type u} [NontriviallyNormedField F]

private theorem isOpen_matrix (hp : ‖(p : F)‖ < 1) (n : ℕ) :
    IsOpen {x : Matrix (Fin n) (Fin n) F | PowLimit p x} := by
  apply isOpen_pow
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => rw [Subsingleton.elim (p : Matrix (Fin n) (Fin n) F) 0, norm_zero]; exact zero_lt_one
  | inr h =>
    rw [← map_natCast (algebraMap F (Matrix (Fin n) (Fin n) F)), norm_algebraMap']
    exact hp

/-- A closed linear embedding detects topological unipotence and its openness. -/
theorem isOpen_topUnipotent [CompleteSpace F] (hp : ‖(p : F)‖ < 1)
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    IsOpen {x : rationalPoints G | IsTopUnipotent p x} := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  let A := Matrix (Fin n) (Fin n) F
  let f : rationalPoints G →* A := (Units.coeHom A).comp ρ.rationalMatrix
  have he : IsEmbedding f := (@embedding_val A _
    (inferInstanceAs (CompleteSpace (Fin n → Fin n → F)))).comp
    (ρ.isClosedEmbedding_rationalMatrix hρ).isEmbedding
  have hiff (x : rationalPoints G) : IsTopUnipotent p x ↔ PowLimit p (f x) := by
    unfold IsTopUnipotent PowLimit
    rw [he.tendsto_nhds_iff]
    simp only [Function.comp_def, map_pow, map_one]
  simp_rw [hiff]
  exact (isOpen_matrix hp n).preimage he.continuous

end Langlands.Endoscopy.Weighted.ToralDensity
