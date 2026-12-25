import Langlands.Stabilization.Local.WeightedCharacters.FibreSupport
import Langlands.LinearAlgebra.GMFamilySplittingMeasures
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Compact slices in the formula for induced characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open LeviTriangle MeasureTheory Topology Langlands.GMFamily

universe u v r

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type v} (V : Λ → Submodule ℝ E) (m l : Λ) (X : E)

theorem fibreHeight_embedding (hd : Disjoint (V m) (V l)) :
    IsClosedEmbedding (fibreHeight V m l X) := by
  let P := (V l)ᗮ.starProjection
  let T := P.toLinearMap.comp (V m).subtype
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    change (V l)ᗮ.starProjection (z : E) = 0 at hz
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at hz
    exact Subtype.ext (Submodule.disjoint_def.mp hd _ z.property hz)
  have he := (Homeomorph.addLeft (P X)).isClosedEmbedding.comp
    (LinearMap.isClosedEmbedding_of_injective hT)
  have e : fibreHeight V m l X = Homeomorph.addLeft (P X) ∘ T := by
    funext z
    exact map_add P X (z : E)
  rw [e]
  exact he

private theorem fixed_height (g : Λ) (hm : V m ≤ V g) (hl : V l ≤ V g) (z : V m) :
    (V g)ᗮ.starProjection (fibreHeight V m l X z) = (V g)ᗮ.starProjection X := by
  have hz : (V g)ᗮ.starProjection (z : E) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hm z.property
  have h := Submodule.starProjection_comp_starProjection_of_le (Submodule.orthogonal_le hl)
  change ((V g)ᗮ.starProjection.comp (V l)ᗮ.starProjection) (X + z) = _
  rw [h, map_add, hz, add_zero]

private theorem count_support {Y : Type r} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [DiscreteTopology Y] {f : Y → ℂ}
    (h : HasCompactSupport f) : Integrable f Measure.count ∧ ∃ s : Finset Y,
      (↑s : Set Y) = Function.support f ∧ (∫ y, f y ∂Measure.count) = ∑ y ∈ s, f y := by
  classical
  have hf : (Function.support f).Finite :=
    (IsCompact.finite_of_discrete h).subset (subset_tsupport f)
  let s := hf.toFinset
  have he : (↑s : Set Y) = Function.support f := hf.coe_toFinset
  have hz : ∀ y ∉ s, f y = 0 := by
    intro y hy
    by_contra hn
    exact hy (show y ∈ (s : Set Y) by rw [he]; exact hn)
  have hi : Integrable f Measure.count := by
    refine integrable_count_iff.mpr (summable_of_ne_finset_zero (s := s) ?_)
    intro y hy
    simp [hz y hy]
  refine ⟨hi, s, he, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (s : Set Y)) hz,
    setIntegral_finset s hi.integrableOn]
  simp [measureReal_def]

theorem fibreSupport : FibreSupportStatement.{u, v, r} := by
  intro E _ _ _ Λ _ V g m l X hV hd
  unfold d at hd
  split at hd
  next h =>
    have hg : V m ⊔ V l = V g := (hV m l).symm.trans (congrArg V h)
    obtain ⟨hm, hl⟩ := sup_le_iff.mp hg.le
    have he := fibreHeight_embedding V m l X ((measureFactor_ne_zero_iff hm hl).mp hd).1
    have hx := fixed_height V m l X g hm hl
    refine ⟨he, hx, ?_⟩
    intro Y _ _ _ _ ι hι S f hS hf
    have hf' : HasCompactSupport f := by
      apply HasCompactSupport.of_support_subset_isCompact
        ((he.comp hι).isProperMap.isCompact_preimage hS)
      intro y hy
      exact ⟨hf y hy, hx (ι y)⟩
    refine ⟨hf', fun μ _ hc => hc.integrable_of_hasCompactSupport hf', ?_⟩
    intro hdY
    exact count_support hf'
  next => exact False.elim (hd rfl)

end Langlands.Stabilization.Local.WeightedCharacters
