import Langlands.Representation.RealReductive.ConnectedLimitEigendistribution
import Langlands.Representation.Archimedean.HarishChandraLocalHaarRepresentative

/-! # Regular representatives and global trace identities for connected limits -/

noncomputable section

open MeasureTheory Set TopologicalSpace Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean Langlands.Geometry.Manifold
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [ConnectedSpace G] (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)

open private Langlands.RealReductive.RealReductiveGroup.weylDiscriminantCoefficients_eq_coeff from
  Langlands.Representation.RealReductive.RealReductiveHarishChandraClass

/-- The discriminant index on a connected group is the generalized fixed
dimension of any regular element in the manifold formulation. -/
theorem weylDiscriminant_eq_shiftedCoeff_of_regular {b : G} (hb : IsHarishChandraRegular I b)
    (g : G) : R.weylDiscriminant g =
      (shiftedAdjointCharpoly I g).coeff (adjointGeneralizedFixedDimension I b) := by
  classical
  have hcoeff := Langlands.RealReductive.RealReductiveGroup.weylDiscriminantCoefficients_eq_coeff R
  unfold weylDiscriminant
  rw [hcoeff]
  congr 1
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨b, by simp [PreconnectedSpace.connectedComponent_eq_univ], ?_⟩, ?_⟩
  · rw [hcoeff]
    exact (shiftedAdjointCharpoly_coeff_ne_zero_iff_of_regular I hb b).mpr hb
  · rintro j hj ⟨x, _, hx⟩
    rw [hcoeff] at hx
    have hl := hb x
    rw [adjointGeneralizedFixedDimension_eq_natTrailingDegree I x] at hl
    exact (not_lt.mpr (hl.trans (Polynomial.natTrailingDegree_le_of_ne_zero hx))) hj

/-- The two regular sets agree for a connected linear real reductive group. -/
theorem regularSet_eq_harishChandraRegular : R.regularSet = Reg := by
  let := R.t2Space
  ext g
  refine ⟨fun h => R.isHarishChandraRegular_of_isRegular R.isInnerType_of_connectedSpace h,
    fun hg => ?_⟩
  change R.weylDiscriminant g ≠ 0
  rw [R.weylDiscriminant_eq_shiftedCoeff_of_regular hg]
  exact (shiftedAdjointCharpoly_coeff_ne_zero_iff_of_regular I hg g).mpr hg

namespace IsLimitOfDiscreteSeries

variable {R} {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, w} G}
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  [MeasurableSpace G] [BorelSpace G]


/-- The Haar measure on the ambient group obtained from the full zero group. -/
def ambientHaar (h : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) : Measure G :=
  μ.map (R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan h.1))

theorem ambientHaar_isHaarMeasure : (hlim.ambientHaar μ).IsHaarMeasure :=
  (R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan hlim.1)).isHaarMeasure_map μ

/-- The invariant eigendistribution of a limit has a smooth representative on the regular set. -/
theorem exists_smoothRepresentative (hirr : δ.IsIrreducible) :
    ∃ θ : G → ℂ, IsSmoothHaarRepresentativeOn I (hlim.ambientHaar μ) (hlim.manifoldTrace μ) Reg θ := by
  let := R.t2Space
  let := R.secondCountableTopology
  let := hlim.ambientHaar_isHaarMeasure μ
  have h := (hlim.eigendistribution μ hirr).hasSmoothLocalHaarDensityOn_regular I
    (R.isHarishChandraClass R.isInnerType_of_connectedSpace) (hlim.ambientHaar μ)
  exact h.exists_smoothHaarRepresentative I (hlim.ambientHaar μ)

private theorem transport_test {θ : G → ℂ} (f : TestFunction R 1)
    (h : ∀ q : Test, q.val = f.val → Integrable (fun g => q.val g * θ g) (hlim.ambientHaar μ) ∧
      hlim.manifoldTrace μ q = ∫ g, q.val g * θ g ∂hlim.ambientHaar μ) :
    Integrable (fun g : R.zeroGroup => f.val g * θ g) μ ∧
      HasTraceOn δ.action R.zeroGroup μ f.val (∫ g : R.zeroGroup, f.val g * θ g ∂μ) := by
  let h₀ := R.zeroGroup_eq_top_of_isCompactCartan hlim.1
  let hs := R.lieSplitComponent_eq_bot_of_isCompactCartan hlim.1
  let q := (R.fullSliceTestEquiv h₀ hs).symm f
  let emb := (R.fullSliceEquiv h₀).toHomeomorph.measurableEmbedding
  obtain ⟨hint, he⟩ := h q rfl
  refine ⟨emb.integrable_map_iff.mp hint, (hasTraceOn_iff_integratedOperator δ μ f _).mpr
    ⟨hlim.traceClass μ f, ?_⟩⟩
  exact he.trans (emb.integral_map (μ := μ) (fun g : G => q.val g * θ g))

/-- The same representative supplies the slice trace on tests supported anywhere in the regular set. -/
theorem localTrace_of_smoothRepresentative {θ : G → ℂ}
    (hθ : IsSmoothHaarRepresentativeOn I (hlim.ambientHaar μ) (hlim.manifoldTrace μ) Reg θ) :
    IsLocalRegularTraceDensity (R := R) δ 1 μ θ := by
  have hc := hθ.1.continuousOn
  rw [← R.regularSet_eq_harishChandraRegular] at hc
  refine ⟨hc, fun x hx => ⟨⟨R.regularSet, R.isOpen_regularSet⟩, hx, Subset.rfl, fun f hf => ?_⟩⟩
  apply hlim.transport_test μ f
  intro q hq
  apply hθ.2.2
  rw [hq, ← R.regularSet_eq_harishChandraRegular]
  exact hf

set_option maxHeartbeats 1400000 in
/-- Local integrable trace densities near points with split adjoint difference
suffice to extend the regular trace formula to arbitrary tests. -/
theorem regularCharacter_of_splitLocalHaar {θ : G → ℂ}
    (hθ : IsSmoothHaarRepresentativeOn I (hlim.ambientHaar μ) (hlim.manifoldTrace μ) Reg θ)
    (hlocal : ∀ a : G, IsCompl (LinearMap.range (conjugationDifference I a))
        (LinearMap.ker (conjugationDifference I a)) →
      ∃ U : Opens G, a ∈ U ∧ ∃ η : G → ℂ,
        IsLocalHaarRepresentativeOn I (hlim.ambientHaar μ) (hlim.manifoldTrace μ) U η) :
    IsRegularCharacterFunction (R := R) δ 1 μ (θ ∘ Subtype.val) := by
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let := hlim.ambientHaar_isHaarMeasure μ
  let ν := hlim.ambientHaar μ
  have hclass := R.isHarishChandraClass R.isInnerType_of_connectedSpace
  have hD := hlim.invariant_manifoldTrace μ
  have hloc (g : G) : ∃ U : Opens G, g ∈ U ∧ ∃ η : G → ℂ,
      IsLocalHaarRepresentativeOn I ν (hlim.manifoldTrace μ) U η := by
    obtain ⟨a, ha, hmem⟩ := hasSplitAdjointConjugacyLimit I hclass g
    obtain ⟨U, hU, η, hη⟩ := hlocal a ha
    obtain ⟨_, hk, k, rfl⟩ := mem_closure_iff.mp hmem U U.isOpen hU
    let V : Opens G := ⟨(fun y : G => k * y * k⁻¹) ⁻¹' (U : Set G),
      U.isOpen.preimage (contMDiff_conjugation I k).continuous⟩
    exact ⟨V, hk, _, hη.conjugation I ν hclass hD k⟩
  have hRae : ∀ᵐ x ∂ν, IsHarishChandraRegular I x :=
    ae_iff.mpr (measure_zero_not_isHarishChandraRegular_of_harishChandraClass I hclass ν)
  obtain ⟨hθint, hrep⟩ := hθ.extend_of_local I ν (isOpen_setOf_isHarishChandraRegular I) hRae hloc
  have htest (f : TestFunction R 1) := hlim.transport_test μ (θ := θ) f (fun q _ =>
    ⟨hθint.integrable_smul_left_of_hasCompactSupport q.contMDiff.continuous q.hasCompactSupport,
      hrep q⟩)
  refine ⟨?_, fun f hf => (htest ⟨f, hf⟩).1, fun f hf => (htest ⟨f, hf⟩).2⟩
  exact (hlim.localTrace_of_smoothRepresentative μ hθ).1.comp
    continuous_subtype_val.continuousOn (fun _ hx => hx)

end IsLimitOfDiscreteSeries

end Langlands.RealReductive.RealReductiveGroup
