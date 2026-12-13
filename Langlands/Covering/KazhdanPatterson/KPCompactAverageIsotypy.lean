import Langlands.Covering.KazhdanPatterson.KPThetaFiniteFactorizationReduction
import Langlands.Covering.CentralCoverCompactKernelAverage
import Langlands.Analysis.CompactHeightAverage
import Langlands.Representation.Smooth.IsotypicSeparation
import Langlands.Representation.Smooth.Transfer.StabilizerProof

/-! # Isotypy from compact averages -/

noncomputable section
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Langlands.Covering.CentralCover Langlands.CompactRepresentativeWeights
open scoped _root_.Topology

variable {G X V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [AddCommGroup V] [Module ℂ V]

/-- Isotypy of a subspace containing all finite-weight averages detects isotypy
on a smooth space of functions continuous along compact orbits. -/
theorem isRightTranslationIsotypic_of_compactAverage
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (hadm : IsAdmissible ρ)
    (j : G →* X) (W W₀ : Submodule ℂ (X → ℂ)) (hle : W₀ ≤ W)
    (hst : ∀ g, ∀ x ∈ W, Whittaker.rightTranslation ℂ X (j g) x ∈ W)
    (hst₀ : ∀ g, ∀ x ∈ W₀, Whittaker.rightTranslation ℂ X (j g) x ∈ W₀)
    (hfix : ∀ x ∈ W, ∀ᶠ g in 𝓝 (1 : G), Whittaker.rightTranslation ℂ X (j g) x = x)
    (B : Subgroup X) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (m : Measure B) [IsFiniteMeasure m] [m.IsHaarMeasure] [m.InnerRegularCompactLTTop]
    (hcomm : ∀ g (b : B), Commute (j g) (b : X))
    (hc : ∀ x ∈ W, ∀ y : X, Continuous fun b : B => x (y * b))
    (hav : ∀ a ∈ finiteWeights, ∀ x ∈ W, coverRightCompactKernelAverage B m a x ∈ W₀)
    (hiso : IsRightTranslationIsotypic ρ j W₀) : IsRightTranslationIsotypic ρ j W := by
  let π := translationOn j W hst
  let π₀ := translationOn j W₀ hst₀
  have hs : IsSmooth π := by
    intro x
    apply (isSmoothVector_iff_isOpen_stabilizer x).mpr
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [hfix x x.property] with g hg
    exact Subtype.ext hg
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_of_isRightTranslationIsotypic j W₀ ρ hiso
  apply isRightTranslationIsotypic_of_iSup_range j W hst ρ ⟨x, hle hx, hx0⟩
  have hs₀ : HasSeparatingIntertwiners π₀ ρ :=
    hasSeparatingIntertwiners_of_isotypicPart_eq_top
      (iSup_range_translationOn j W₀ ρ π₀ (fun _ _ => rfl) hiso)
  suffices h : HasSeparatingIntertwiners π ρ from h.isotypicPart_eq_top hs hadm
  intro v hv
  apply Subtype.ext
  funext y
  let F : C(B, ℂ) := ⟨fun b => v.val (y * b), hc v v.property y⟩
  suffices h : F = 0 by simpa [F] using DFunLike.congr_fun h (1 : B)
  apply Analysis.CompactHeightAverage.eq_of_finiteWeights m
  intro a ha
  let T : π.IntertwiningMap π₀ :=
    { toLinearMap :=
        { toFun := fun u => ⟨_, hav a ha u u.property⟩
          map_add' := by
            intro u w
            apply Subtype.ext
            funext z
            change (∫ b : B, a b * (u.val (z * b) + w.val (z * b)) ∂m) = _
            simp_rw [mul_add]
            rw [integral_add (f := fun b : B => a b * u.val (z * b))
              (g := fun b : B => a b * w.val (z * b))
              ((a.continuous.mul (hc u u.property z)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
              ((a.continuous.mul (hc w w.property z)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))]
            rfl
          map_smul' := by
            intro c u
            apply Subtype.ext
            funext z
            change (∫ b : B, a b * (c * u.val (z * b)) ∂m) = c * ∫ b : B, a b * u.val (z * b) ∂m
            simp_rw [mul_left_comm _ c, integral_const_mul] }
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro u
        apply Subtype.ext
        funext z
        change (∫ b : B, a b * u.val (z * b * j g) ∂m) = ∫ b : B, a b * u.val (z * j g * b) ∂m
        simp_rw [mul_assoc, fun b : B => (hcomm g b).eq] }
  have hz : T v = 0 := hs₀ _ (fun f => hv (f.comp T))
  simp only [ContinuousMap.zero_apply, mul_zero, integral_zero]
  exact congrFun (congrArg Subtype.val hz) y

end Langlands.KazhdanPatterson
