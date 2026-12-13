import Langlands.Representation.RealReductive.HarishChandraTraceCompression
import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.BifiniteReproduction
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.TensoringTrace
import Langlands.Representation.Archimedean.OrthogonalCompactFiniteDensity

/-! # Compact averages as compressions of Harish-Chandra modules -/

noncomputable section

open Filter Langlands.Analysis Langlands.Archimedean Langlands.CompactRepresentativeWeights
  Langlands.FiniteVectors Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.CompactCompression

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

private theorem integral_mem_span {K E : Type*} [MeasurableSpace K] {ν : Measure K}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : K → E) (a : K → ℂ) (hf : Integrable (fun k => a k • f k) ν)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f))) :
    ∫ k, a k • f k ∂ν ∈ Submodule.span ℂ (Set.range f) := by
  let M := Submodule.span ℂ (Set.range f)
  let : IsClosed (M : Set E) := M.closed_of_finiteDimensional
  apply (Submodule.Quotient.mk_eq_zero M).1
  change M.mkQL (∫ k, a k • f k ∂ν) = 0
  rw [← M.mkQL.integral_comp_comm hf]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun k => (Submodule.Quotient.mk_eq_zero M).2
    (M.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)))

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  [MeasurableSpace G] [BorelSpace G]

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Kc" => R.maximalCompact
local notation "Words" => FreeAlgebra ℂ (Kc ⊕ R.complexLieAlgebra)

variable (ν : Measure R.maximalCompact) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (π : HilbertRepresentation.{v,w} G)

local notation "X" => hilbertGKModule R π
local notation "ι₀" => hcIncl R π
local notation "ρ" => normCompactRepresentation Kc π.action

omit [MeasurableSpace G] [BorelSpace G] in
private theorem finite_tuple {ι : Type} [Fintype ι] (y : ι → (X).Space) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Kc =>
      fun i => π.action (k : G) (ι₀ (y i)))) := by
  let M (i : ι) := orbitSpan ρ (ι₀ (y i))
  let (i : ι) : FiniteDimensional ℂ (M i) := (y i).property.1
  let L : (∀ i, M i) →ₗ[ℂ] (ι → π.Space) :=
    LinearMap.pi fun i => (M i).subtype.comp (LinearMap.proj i)
  let : FiniteDimensional ℂ L.range := LinearMap.finiteDimensional_range L
  apply Submodule.finiteDimensional_of_le (S₂ := L.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact ⟨fun i => ⟨_, action_mem_orbitSpan ρ k (ι₀ (y i))⟩, rfl⟩

private theorem interpolate_tuple (a : C(Kc, ℂ)) {ι : Type} [Fintype ι] (y : ι → (X).Space) :
    ∃ b : Words, ∀ i, ι₀ ((X).wordAction b (y i)) = average Kc ν π a (ι₀ (y i)) := by
  let f (k : Kc) (i : ι) := π.action (k : G) (ι₀ (y i))
  have hf : Continuous f := continuous_pi fun i =>
    π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have hi : Integrable (fun k => a k • f k) ν := (a.continuous.smul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let L : Words →ₗ[ℂ] (ι → π.Space) := LinearMap.pi fun i =>
    (ι₀).comp ((LinearMap.applyₗ (y i)).comp (X).wordAction.toLinearMap)
  have hL : Submodule.span ℂ (Set.range f) ≤ L.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    refine ⟨FreeAlgebra.ι ℂ (.inl k), ?_⟩
    funext i
    change ι₀ ((X).wordAction (FreeAlgebra.ι ℂ (.inl k)) (y i)) = _
    rw [GKModule.wordAction_compact]
    rfl
  obtain ⟨b,hb⟩ := hL (integral_mem_span f a hi (finite_tuple π y))
  refine ⟨b, fun i => ?_⟩
  let p : (ι → π.Space) →L[ℂ] π.Space := ContinuousLinearMap.proj i
  exact (congrArg p hb).trans (p.integral_comp_comm hi).symm

private theorem average_range_le (hadm : IsAdmissibleLC π.action Kc)
    {a : C(Kc, ℂ)} (ha : IsLeftFinite a) :
    (average Kc ν π a).range ≤ harishChandraSpace R π.toFrechet := by
  rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm]
  obtain ⟨d, σ, F, u, _, rfl, hF⟩ := exists_leftRegular_matrixType ha
  rintro _ ⟨v, rfl⟩
  exact isFiniteVector_compactWeightedOrbit Kc ν π.action π.continuous_action σ F
    (fun k t v => by rw [hF, leftRegular_apply]) u v

/-- Factor the compact average through its range. A single word polynomial
interpolates the average on a basis of each finite-dimensional subspace. -/
def wordCompression (hadm : IsAdmissibleLC π.action Kc) {a : C(Kc, ℂ)}
    (ha : IsLeftFinite a) : (X).WordCompression where
  Space := (average Kc ν π a).range
  finite := finite_average Kc ν π hadm ha
  i := Submodule.inclusion (average_range_le ν π hadm ha)
  p := (average Kc ν π a).rangeRestrict.toLinearMap.comp ι₀
  interpolate W hW := by
    let e := Module.finBasis ℂ W
    obtain ⟨b,hb⟩ := interpolate_tuple ν π a (fun i => (e i).val)
    have he : (ι₀).comp (((X).wordAction b).comp W.subtype) =
        (average Kc ν π a).toLinearMap.comp ((ι₀).comp W.subtype) := e.ext hb
    exact ⟨b, fun y hy => Subtype.ext (LinearMap.congr_fun he ⟨y,hy⟩)⟩

theorem wordCompression_apply (hadm : IsAdmissibleLC π.action Kc) {a : C(Kc, ℂ)}
    (ha : IsLeftFinite a) (x : (X).Space) :
    ι₀ ((wordCompression ν π hadm ha).i ((wordCompression ν π hadm ha).p x)) =
      average Kc ν π a (ι₀ x) := rfl

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞

/-- On any compact-finite vector, some left-finite weight reproduces the vector exactly. -/
theorem exists_average_eq_self [T2Space G] (x : (X).Space) :
    ∃ a : C(Kc, ℂ), IsLeftFinite a ∧ average Kc ν π a (ι₀ x) = ι₀ x := by
  let P := compactWeightedOrbitWeightMap ν (π.action.comp (Kc).subtype)
    (continuous_action_maximalCompact R π.toFrechet) (ι₀ x)
  let W := (finiteWeights (K := Kc)).toSubalgebra.toSubmodule.map P
  let : FiniteDimensional ℂ (orbitSpan ρ (ι₀ x)) := x.property.1
  have hW : W ≤ orbitSpan ρ (ι₀ x) := by
    rintro _ ⟨a, _, rfl⟩
    exact integral_mem_span (fun k : Kc => π.action (k : G) (ι₀ x)) a
      (integrable_compactWeightedOrbit ν π.action π.continuous_action
        ⟨Subtype.val, continuous_subtype_val⟩ a (ι₀ x)) this
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hW
  obtain ⟨a, _, _, ha, hfinite⟩ := exists_finiteWeights_chartTail (R := R) ν
  have ht : Tendsto (fun n => P (a n)) atTop (𝓝 (ι₀ x)) := by
    have ht' := tendsto_integral_smul_of_chartTail I ν (fun g => π.action g (ι₀ x))
      (π.continuous_action.comp (continuous_id.prodMk continuous_const)) a ha
    simp only [map_one, one_apply_eq_self] at ht'
    exact ht'
  have hx : ι₀ x ∈ W := W.closed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun n => ⟨a n, hfinite n, rfl⟩)
  obtain ⟨b,hb,he⟩ := hx
  exact ⟨b,hb,he⟩

end Langlands.RealReductive.CompactCompression
