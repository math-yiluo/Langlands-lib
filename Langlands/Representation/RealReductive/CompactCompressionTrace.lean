import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.RealReductive.SphericalXiWeightTranslation
import Langlands.Representation.Archimedean.CompactWeightedOrbit
import Langlands.Representation.Plancherel.FiniteMatrixOpennessProof
import Langlands.Analysis.OperatorTraceFiniteCompression
import Mathlib.LinearAlgebra.Trace

/-! # Recovering coefficients from traces of finite-rank compact averages -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

namespace Langlands.RealReductive.CompactCompression

variable {G : Type*} [Group G] [TopologicalSpace G]
  (π : HilbertRepresentation G) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] (i : V →L[ℂ] π.Space) (p : π.Space →L[ℂ] V)

/-- The family `p π(g) i`. No idempotence of `i p` is assumed. -/
def matrix (g : G) : Module.End ℂ V := (p.comp ((π.action g).comp i)).toLinearMap

omit [FiniteDimensional ℂ V] in
@[simp] theorem matrix_apply (g : G) (v : V) : matrix π i p g v = p (π.action g (i v)) := rfl

/-- An irreducible action generates the full endomorphism algebra even after compression. -/
theorem adjoin_matrix [Nontrivial V] (hirr : π.IsIrreducible)
    (hi : Function.Injective i) (hp : Function.Surjective p) :
    Algebra.adjoin ℂ (Set.range (matrix π i p)) = ⊤ := by
  apply Plancherel.FiniteMatrixOpenness.adjoin_eq_top_of_irreducible
  intro U hU
  let W := ⨅ g : G, U.comap (p.comp (π.action g)).toLinearMap
  have hw (x : π.Space) : x ∈ W ↔ ∀ g, p (π.action g x) ∈ U := by
    simp [W, Submodule.mem_iInf]
  have hc : IsClosed (W : Set π.Space) := by
    have he : (W : Set π.Space) = ⋂ g : G, (p.comp (π.action g)) ⁻¹' (U : Set V) := by
      ext x
      rw [Set.mem_iInter]
      exact hw x
    rw [he]
    exact isClosed_iInter fun g => U.closed_of_finiteDimensional.preimage (p.comp (π.action g)).continuous
  have hs : ∀ g, ∀ x ∈ W, π.action g x ∈ W := by
    intro g x hx
    exact (hw _).mpr fun h => by simpa using (hw x).mp hx (h * g)
  rcases hirr.2 W hc hs with h | h
  · left
    apply eq_bot_iff.mpr
    intro v hv
    have hmem : i v ∈ W := (hw _).mpr fun g => hU g v hv
    rw [h, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot]
    exact hi (hmem.trans (map_zero i).symm)
  · right
    apply top_unique
    intro v _
    obtain ⟨x, rfl⟩ := hp v
    simpa using (hw x).mp (by rw [h]; exact Submodule.mem_top) 1

/-- The diagonal expansion of the trace with an endomorphism inserted. -/
theorem trace_matrix (T : Module.End ℂ V) (g : G) :
    LinearMap.trace ℂ V (T * matrix π i p g) =
      ∑ j, ⟪stdOrthonormalBasis ℂ V j, T (p (π.action g (i (stdOrthonormalBasis ℂ V j))))⟫_ℂ := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (stdOrthonormalBasis ℂ V).toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

/-- The initial trace is the trace of the compact average composed with the action. -/
theorem trace_matrix_one (g : G) :
    LinearMap.trace ℂ V (1 * matrix π i p g) = operatorTrace ((i.comp p).comp (π.action g)) := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  rw [trace_matrix, ContinuousLinearMap.comp_assoc,
    (operatorTrace_finite_compression i (p.comp (π.action g))).2,
    operatorTrace_eq_sum_diagonal (stdOrthonormalBasis ℂ V)]
  rfl

variable {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsProbabilityMeasure ν] (a : C(K, ℂ))

/-- Inserting a compressed translate amounts to another compact integral. -/
theorem trace_mul_matrix (ha : ∀ x, i (p x) = ∫ k, a k • π.action (k : G) x ∂ν)
    (T : Module.End ℂ V) (h g : G) :
    LinearMap.trace ℂ V (T * matrix π i p h * matrix π i p g) =
      ∫ k, a k * LinearMap.trace ℂ V (T * matrix π i p (h * (k : G) * g)) ∂ν := by
  let b := stdOrthonormalBasis ℂ V
  let L (j : Fin (Module.finrank ℂ V)) := (innerSL ℂ (b j)).comp
    ((LinearMap.toContinuousLinearMap T).comp (p.comp (π.action h)))
  let F (j : Fin (Module.finrank ℂ V)) (k : K) := a k • π.action (k : G) (π.action g (i (b j)))
  have hF (j) : Integrable (F j) ν := Archimedean.integrable_compactWeightedOrbit ν π.action
    π.continuous_action ⟨Subtype.val, continuous_subtype_val⟩ a _
  rw [trace_matrix]
  calc
    _ = ∑ j, L j (∫ k, F j k ∂ν) := by
      simp only [Module.End.mul_apply, matrix_apply, ha, L, b, F, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply]
    _ = ∫ k, ∑ j, L j (F j k) ∂ν := by
      rw [integral_finsetSum _ (fun j _ => (L j).integrable_comp (hF j))]
      exact Finset.sum_congr rfl fun j _ => ((L j).integral_comp_comm (hF j)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with k
      rw [trace_matrix, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [L, F, b]

variable [IsTopologicalGroup G] {W : G → ℝ}

/-- The trace with insertion `T` is bounded by a constant times `W`. -/
def TraceBound (W : G → ℝ) (T : Module.End ℂ V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖LinearMap.trace ℂ V (T * matrix π i p g)‖ ≤ C * W g

/-- Compact translation control propagates the estimate through each generator. -/
theorem traceBound_mul_matrix (ha : ∀ x, i (p x) = ∫ k, a k • π.action (k : G) x ∂ν)
    (hW : HasCompactTranslateBounds W) (T : Module.End ℂ V) (ht : TraceBound π i p W T)
    (h : G) : TraceBound π i p W (T * matrix π i p h) := by
  obtain ⟨C, hC, hT⟩ := ht
  obtain ⟨B, hB, htr⟩ := hW (isCompact_range (f := fun k : K => h * (k : G))
    (continuous_const.mul continuous_subtype_val)) (isCompact_singleton (x := (1 : G)))
  have : 0 ≤ B := by linarith
  refine ⟨‖a‖ * (C * B), by positivity, fun g => ?_⟩
  rw [trace_mul_matrix π i p ν a ha]
  suffices hh : ∀ᵐ k : K ∂ν,
      ‖a k * LinearMap.trace ℂ V (T * matrix π i p (h * (k : G) * g))‖ ≤ ‖a‖ * (C * B) * W g by
    simpa using norm_integral_le_of_norm_le_const hh
  filter_upwards with k
  have hw : W (h * (k : G) * g) ≤ B * W g := by
    simpa using (htr ⟨k, rfl⟩ (Set.mem_singleton (1 : G)) g).1
  rw [norm_mul, mul_assoc ‖a‖, mul_assoc C]
  exact mul_le_mul (a.norm_coe_le_norm k)
    ((hT _).trans (mul_le_mul_of_nonneg_left hw hC)) (norm_nonneg _) (norm_nonneg _)

/-- The trace estimate for the identity propagates to all insertions. -/
theorem traceBound_all [Nontrivial V] (hirr : π.IsIrreducible)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (ha : ∀ x, i (p x) = ∫ k, a k • π.action (k : G) x ∂ν)
    (hW : HasCompactTranslateBounds W) (h1 : TraceBound π i p W 1) (S : Module.End ℂ V) :
    TraceBound π i p W S := by
  have hs : S ∈ Algebra.adjoin ℂ (Set.range (matrix π i p)) := by
    rw [adjoin_matrix π i p hirr hi hp]; exact Algebra.mem_top
  suffices hh : ∀ T, TraceBound π i p W T → TraceBound π i p W (T * S) by
    simpa using hh 1 h1
  induction hs using Algebra.adjoin_induction with
  | mem X hx =>
    obtain ⟨h, rfl⟩ := hx
    exact fun T ht => traceBound_mul_matrix π i p ν a ha hW T ht h
  | algebraMap r =>
    rintro T ⟨C, hC, ht⟩
    refine ⟨‖r‖ * C, by positivity, fun g => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, map_smul,
      smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht g) (norm_nonneg _)
  | add X Y _ _ hx hy =>
    intro T ht
    obtain ⟨C, hC, hc⟩ := hx T ht
    obtain ⟨D, hD, hd⟩ := hy T ht
    refine ⟨C + D, by positivity, fun g => ?_⟩
    rw [mul_add, add_mul, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hc g) (hd g))
  | mul X Y _ _ hx hy =>
    intro T ht
    rw [← mul_assoc]
    exact hy _ (hx T ht)

/-- A trace estimate for a finite-rank average controls every coefficient compressed
on both sides by the same average. -/
theorem coefficient_bound (hirr : π.IsIrreducible) (P : π.Space →L[ℂ] π.Space)
    (hfin : FiniteDimensional ℂ P.range)
    (ha : ∀ x, P x = ∫ k, a k • π.action (k : G) x ∂ν)
    (hW : HasCompactTranslateBounds W)
    (htrace : ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖operatorTrace (P.comp (π.action g))‖ ≤ C * W g)
    (x : π.Space) (ℓ : π.Space →L[ℂ] ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖ℓ (P (π.action g (P x)))‖ ≤ C * W g := by
  let j := P.range.subtypeL
  let q := P.rangeRestrict
  rcases subsingleton_or_nontrivial P.range with hs | hn
  · have hz (y) : P y = 0 := congrArg j (Subsingleton.elim (q y) 0) |>.trans (map_zero j)
    exact ⟨0, le_rfl, by simp [hz]⟩
  have h1 : TraceBound π j q W 1 := by
    obtain ⟨C, hC, hc⟩ := htrace
    refine ⟨C, hC, fun g => ?_⟩
    rw [trace_matrix_one]
    exact hc g
  let l := (ℓ.comp j).toLinearMap
  let T := l.smulRight (q x)
  have hq : Function.Surjective q := by
    rintro ⟨_, y, rfl⟩
    exact ⟨y, rfl⟩
  obtain ⟨C, hC, hc⟩ := traceBound_all π j q ν a hirr Subtype.val_injective hq ha hW h1 T
  refine ⟨C, hC, fun g => ?_⟩
  have he : T * matrix π j q g = (l.comp (matrix π j q g)).smulRight (q x) := rfl
  specialize hc g
  rw [he, LinearMap.trace_smulRight] at hc
  exact hc

end Langlands.RealReductive.CompactCompression
