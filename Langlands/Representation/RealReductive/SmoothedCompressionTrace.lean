import Langlands.Representation.RealReductive.FullSliceAverageTraceBound

/-! # Recovering coefficients from traces with an extra smoothing operator -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Langlands.Analysis.OperatorIdeals
namespace Langlands.RealReductive.CompactCompression

universe u v w
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (π : HilbertRepresentation.{v,w} G) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] (i : V →L[ℂ] π.Space) (p : π.Space →L[ℂ] V)

/-- The subspace of vectors whose coefficient against `l` has a given growth bound. -/
def boundedVectors (W : G → ℝ) (l : Module.Dual ℂ V) : Submodule ℂ V where
  carrier := {x | ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖l (matrix π i p g x)‖ ≤ C * W g}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨C,hC,hx⟩ ⟨D,hD,hy⟩
    refine ⟨C + D, by positivity, fun g => ?_⟩
    rw [map_add, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx g) (hy g))
  smul_mem' := by
    rintro c x ⟨C,hC,hx⟩
    refine ⟨‖c‖ * C, by positivity, fun g => ?_⟩
    rw [map_smul, map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx g) (norm_nonneg _)

variable {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsProbabilityMeasure ν] (a : C(K, ℂ)) {W : G → ℝ}

private theorem traceBound_mul [Nontrivial V] (hirr : π.IsIrreducible)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (ha : ∀ x, i (p x) = ∫ k, a k • π.action (k : G) x ∂ν)
    (hW : HasCompactTranslateBounds W) (S : Module.End ℂ V) :
    ∀ T, TraceBound π i p W T → TraceBound π i p W (T * S) := by
  have hs : S ∈ Algebra.adjoin ℂ (Set.range (matrix π i p)) := by
    rw [adjoin_matrix π i p hirr hi hp]; exact Algebra.mem_top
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

/-- A trace bound for one insertion gives coefficient bounds on its image. -/
theorem mem_boundedVectors_of_traceBound [Nontrivial V] (hirr : π.IsIrreducible)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (ha : ∀ x, i (p x) = ∫ k, a k • π.action (k : G) x ∂ν)
    (hW : HasCompactTranslateBounds W) (T : Module.End ℂ V) (ht : TraceBound π i p W T)
    (l : Module.Dual ℂ V) (x : V) : T x ∈ boundedVectors π i p W l := by
  obtain ⟨C, hC, hc⟩ := traceBound_mul π i p ν a hirr hi hp ha hW (l.smulRight x) T ht
  refine ⟨C, hC, fun g => ?_⟩
  have he : T * l.smulRight x * matrix π i p g = (l.comp (matrix π i p g)).smulRight (T x) := by
    ext v
    simp
  specialize hc g
  rw [he, LinearMap.trace_smulRight] at hc
  exact hc

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] (R : RealReductiveGroup A G)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

/-- With a full slice the compressed test operators have images spanning the target. -/
theorem eq_top_of_tests [Nontrivial V] (hirr : π.IsIrreducible)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (U : Submodule ℂ V) (hU : ∀ (f : TestFunction R 1) (x : V),
      p (integratedOperator π μ f (i x)) ∈ U) : U = ⊤ := by
  let Z := ⨅ g : G, U.comap (p.comp (π.action g)).toLinearMap
  have hz (x : π.Space) : x ∈ Z ↔ ∀ g, p (π.action g x) ∈ U := by
    simp [Z, Submodule.mem_iInf]
  have hc : IsClosed (Z : Set π.Space) := by
    have he : (Z : Set π.Space) = ⋂ g : G, (p.comp (π.action g)) ⁻¹' (U : Set V) := by
      ext x
      rw [Set.mem_iInter]
      exact hz x
    rw [he]
    exact isClosed_iInter fun g => U.closed_of_finiteDimensional.preimage (p.comp (π.action g)).continuous
  have hstable : ∀ g, ∀ x ∈ Z, π.action g x ∈ Z := by
    intro g x hx
    exact (hz _).mpr fun h => by simpa using (hz x).mp hx (h * g)
  rcases hirr.2 Z hc hstable with h | h
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    suffices hmem : i x ∈ Z by
      rw [h, Submodule.mem_bot] at hmem
      exact (hx (hi (hmem.trans (map_zero i).symm))).elim
    refine (hz _).mpr fun g => ?_
    by_contra hn
    obtain ⟨l, hl, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let L := (LinearMap.toContinuousLinearMap l).comp p
    have ht : Continuous (fun y => L (π.action y (i x))) :=
      L.continuous.comp (π.continuous_action.comp (continuous_id.prodMk continuous_const))
    apply hl
    apply norm_le_zero_iff.mp
    refine fullSlice_pointwise R μ h₀ hs _ ht (fun _ => 0) continuous_const (fun _ => le_rfl) ?_ g
    intro f
    have he : L (integratedOperator π μ f (i x)) = 0 := by
      have hm := Submodule.mem_map_of_mem (f := l) (hU f x)
      rw [hzero] at hm
      exact hm
    change L (∫ y : R.zeroGroup, f.val y • π.action (y : G) (i x) ∂μ) = 0 at he
    rw [← L.integral_comp_comm (integrable_testFunction_action π μ f (i x))] at he
    simp only [map_smul, smul_eq_mul] at he
    simp [he]
  · apply top_unique
    intro v _
    obtain ⟨y, rfl⟩ := hp v
    simpa using (hz y).mp (by rw [h]; exact Submodule.mem_top) 1

omit [IsTopologicalGroup G] in
/-- Inserting a smoothed compression in the matrix trace. -/
theorem trace_insert (B : π.Space →L[ℂ] π.Space) (g : G) :
    LinearMap.trace ℂ V ((p.comp (B.comp i)).toLinearMap * matrix π i p g) =
      operatorTrace ((i.comp p).comp ((π.action g).comp ((i.comp p).comp B))) := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  rw [LinearMap.trace_mul_comm]
  rw [LinearMap.trace_eq_matrix_trace ℂ (stdOrthonormalBasis ℂ V).toBasis]
  rw [ContinuousLinearMap.comp_assoc, (operatorTrace_finite_compression i _).2,
    operatorTrace_eq_sum_diagonal (stdOrthonormalBasis ℂ V)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

/-- Bounds for all smoothed traces suffice, with no uniformity in the smoothing test. -/
theorem coefficient_bound_of_smoothed (hirr : π.IsIrreducible) (P : π.Space →L[ℂ] π.Space)
    (hfin : FiniteDimensional ℂ P.range)
    (ha : ∀ x, P x = ∫ k, a k • π.action (k : G) x ∂ν)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥) (hW : HasCompactTranslateBounds W)
    (ht : ∀ f : TestFunction R 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ g,
      ‖operatorTrace (P.comp ((π.action g).comp (P.comp (integratedOperator π μ f))))‖ ≤ C * W g)
    (x : π.Space) (ℓ : π.Space →L[ℂ] ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖ℓ (P (π.action g (P x)))‖ ≤ C * W g := by
  let j := P.range.subtypeL
  let q := P.rangeRestrict
  rcases subsingleton_or_nontrivial P.range with h | h
  · have hz (y) : P y = 0 := congrArg j (Subsingleton.elim (q y) 0) |>.trans (map_zero j)
    exact ⟨0, le_rfl, by simp [hz]⟩
  have hq : Function.Surjective q := by
    rintro ⟨_, y, rfl⟩
    exact ⟨y, rfl⟩
  let l := (ℓ.comp j).toLinearMap
  change q x ∈ boundedVectors π j q W l
  suffices hh : boundedVectors π j q W l = ⊤ by rw [hh]; exact Submodule.mem_top
  refine eq_top_of_tests π j q R μ hirr Subtype.val_injective hq h₀ hs _ ?_
  intro f v
  let B := integratedOperator π μ f
  refine mem_boundedVectors_of_traceBound π j q ν a hirr Subtype.val_injective hq ha hW
    (q.comp (B.comp j)).toLinearMap ?_ l v
  obtain ⟨C,hC,hc⟩ := ht f
  refine ⟨C,hC,fun g => ?_⟩
  rw [trace_insert]
  exact hc g

end Langlands.RealReductive.CompactCompression
