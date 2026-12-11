import Langlands.Representation.Archimedean.HarishChandraRegularEigenfunction
import Langlands.Representation.RealReductive.FiniteDimensionalTensorCharacter
import Langlands.Representation.RealReductive.RealReductiveHarishChandraClass
import Langlands.Representation.RealReductive.UnitaryAdmissibility

noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
  MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private eqOn_of_test_integrals_eq from
  Langlands.Representation.Archimedean.HarishChandraRegularEigenfunction

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞

/-- Convert a compact manifold test to a slice test when the split Lie component is
trivial and the norm-one subgroup is the whole group. -/
def fullSliceTestOfManifoldTest (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {χ : R.splitComponent →* ℂˣ} (f : Test) : TestFunction R χ :=
  ⟨f.val, (R.mem_testFunction_of_fullSlice h₀ hs).mpr f.property⟩

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} {χ : R.splitComponent →* ℂˣ}
  {π : HilbertRepresentation.{v, w} G} {Θ : R.zeroGroup → ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- On an open neighborhood of any regular point, the regular character of an
irreducible unitary representation on the full slice agrees with a smooth density. -/
theorem exists_smoothOn_fullSliceCharacter [μ.IsHaarMeasure] (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) (hirr : π.IsIrreducible) (hunit : π.IsUnitary)
    (hΘ : IsRegularCharacterFunction π χ μ Θ) {x : G} (hx : R.IsRegular x) :
    ∃ V : Opens G, x ∈ V ∧ (V : Set G) ⊆ R.regularSet ∧
      ∃ a : G → ℂ, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ a V ∧
        EqOn a (Θ ∘ (R.fullSliceEquiv h₀).symm) V := by
  let : T2Space G := R.t2Space
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let e := R.fullSliceEquiv h₀
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  let σ : IrreducibleUnitaryHilbertRepresentation.{v, w} G R.maximalCompact :=
    { Space := π.Space
      action := π.action
      continuous_action := π.continuous_action
      unitary := hunit
      irreducible := hirr
      admissible := R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit }
  let f₀ (f : Test) := R.fullSliceTestOfManifoldTest (χ := χ) h₀ hs f
  have hop (f : Test) : σ.integratedAction I ν f = integratedOperator π μ (f₀ f) := by
    ext y
    rw [σ.integratedAction_apply I ν f y]
    exact e.toHomeomorph.measurableEmbedding.integral_map
      (μ := μ) (fun g : G => f.val g • π.action g y)
  have htrace (f : Test) :
      IsTraceClass (integratedOperator π μ (f₀ f)) ∧
        operatorTrace (integratedOperator π μ (f₀ f)) =
          ∫ g : R.zeroGroup, f.val g * Θ g ∂μ :=
    (hasTraceOn_iff_integratedOperator π μ (f₀ f) _).mp (hΘ.2.2 _ (f₀ f).property)
  have htc (f : Test) : IsTraceClass (σ.integratedAction I ν f) := hop f ▸ (htrace f).1
  obtain ⟨U, hxU, _, a, ha, hrep⟩ :=
    σ.hasSmoothLocalHaarDensityOn_characterTraceLinear I (R.isHarishChandraClass hR) ν htc
      x (R.isHarishChandraRegular_of_isRegular hR hx)
  let V : Opens G := ⟨U ∩ R.regularSet, U.isOpen.inter R.isOpen_regularSet⟩
  refine ⟨V, ⟨hxU, hx⟩, inter_subset_right, a, ha.mono inter_subset_left, ?_⟩
  refine eqOn_of_test_integrals_eq (E := R.lieAlgebra) ν V.isOpen
    (ha.continuousOn.mono inter_subset_left)
    (hΘ.1.comp e.symm.continuous.continuousOn fun g hg => hg.2) ?_
  intro f hf
  obtain ⟨hi, heq⟩ := hrep f (hf.trans inter_subset_left)
  have hcomp :
      (fun g : R.zeroGroup => f.val (e g) * Θ (e.symm (e g))) =
        fun g : R.zeroGroup => f.val g * Θ g :=
    funext fun g => by
      rw [e.symm_apply_apply]
      rfl
  refine ⟨hi, e.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr ?_, ?_⟩
  · change Integrable (fun g : R.zeroGroup => f.val (e g) * Θ (e.symm (e g))) μ
    rw [hcomp]
    exact hΘ.2.1 _ (f₀ f).property
  · calc
      _ = σ.characterTraceLinear I ν htc f := heq.symm
      _ = ∫ g : R.zeroGroup, f.val g * Θ g ∂μ := by
        rw [σ.characterTraceLinear_apply I ν htc f, hop]
        exact (htrace f).2
      _ = _ :=
        ((e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
          (fun g : G => f.val g * (Θ ∘ e.symm) g)).trans
          (congrArg (fun h => ∫ g, h g ∂μ) hcomp)).symm

/-- A smooth compact test represents the product of a full slice character and a
finite-dimensional tensor character on a neighborhood of a regular point. -/
theorem exists_fullSliceTensorCharacterGerm [μ.IsHaarMeasure] (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) (hirr : π.IsIrreducible) (hunit : π.IsUnitary)
    (hΘ : IsRegularCharacterFunction π χ μ Θ) (F : HilbertRepresentation.{v, w} G)
    [FiniteDimensional ℂ F.Space] {x : G} (hx : R.IsRegular x) :
    ∃ V : Opens G, x ∈ V ∧ (V : Set G) ⊆ R.regularSet ∧ ∃ q : Test,
      ∀ g : R.zeroGroup, (g : G) ∈ V → q.val g = Θ g * Matrix.trace (F.finiteDimensionalMatrix g) := by
  let : T2Space G := R.t2Space
  let := R.secondCountableTopology
  let : LocallyCompactSpace R.lieAlgebra := ModelWithCorners.locallyCompactSpace I
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  obtain ⟨U, hxU, hUreg, a, has, hae⟩ := R.exists_smoothOn_fullSliceCharacter hR h₀ hs hirr hunit hΘ hx
  obtain ⟨K, hKx, hKU, hK⟩ := local_compact_nhds (U.isOpen.mem_nhds hxU)
  have hxK : ({x} : Set G) ⊆ interior K :=
    singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hKx)
  obtain ⟨b, hb1, hb0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I isClosed_singleton hxK (n := ⊤)
  rw [nhdsSet_singleton] at hb1
  let q₀ : G → ℂ := fun g => b g • (a g * Matrix.trace (F.finiteDimensionalMatrix g))
  have hqK : tsupport q₀ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro g hg
    by_contra hgK
    change q₀ g ≠ 0 at hg
    simp [q₀, hb0 g hgK] at hg
  have hqs : ContMDiff I 𝓘(ℝ, ℂ) ∞ q₀ := by
    apply contMDiff_of_tsupport
    intro g hg
    have haAt := has.contMDiffAt (U.isOpen.mem_nhds (hKU (hqK hg)))
    exact b.contMDiff.contMDiffAt.smul
      (contDiff_mul.comp_contMDiffAt
        (haAt.prodMk_space (R.contMDiff_trace_finiteDimensionalMatrix F).contMDiffAt))
  let q : Test := ⟨q₀, hqs, hK.of_isClosed_subset (isClosed_tsupport q₀) hqK⟩
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds hxU) hb1)
  refine ⟨⟨V, hVo⟩, hxV, (hV.trans inter_subset_left).trans hUreg, q, fun g hg => ?_⟩
  change b g • (a g * Matrix.trace (F.finiteDimensionalMatrix g)) =
    Θ g * Matrix.trace (F.finiteDimensionalMatrix g)
  have hbg : b g = 1 := (hV hg).2
  have hag := hae (hV hg).1
  change a g = Θ ((R.fullSliceEquiv h₀).symm (R.fullSliceEquiv h₀ g)) at hag
  rw [(R.fullSliceEquiv h₀).symm_apply_apply] at hag
  rw [hbg, one_smul, hag]

end Langlands.RealReductive.RealReductiveGroup
