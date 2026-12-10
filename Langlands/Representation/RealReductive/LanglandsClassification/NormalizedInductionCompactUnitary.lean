import Langlands.Representation.RealReductive.InducedRepresentation
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Unitarity of the compact action on normalized induction

On the compact picture, left translation by the maximal compact subgroup
preserves the Haar probability measure and hence the Hilbert inner product.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Every maximal compact element acts unitarily on normalized induction. -/
def NormalizedInductionCompactUnitaryStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual),
    let π := P.normalizedInduction σ ν
    ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ

theorem normalizedInductionCompactUnitary :
    NormalizedInductionCompactUnitaryStatement.{u, v, w} R := by
  intro P σ ν
  dsimp only
  intro k x y
  let L : P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ ν :=
    (P.normalizedInduction σ ν).action (k : G)
  let h := measurePreserving_mul_left R.maximalCompactHaar k⁻¹
  let T : Lp σ.Space 2 R.maximalCompactHaar →ₗᵢ[ℂ] Lp σ.Space 2 R.maximalCompactHaar :=
    Lp.compMeasurePreservingₗᵢ ℂ (k⁻¹ * ·) h
  have hRestrict (F : P.normalizedInductionSmooth σ ν) :
      P.normalizedInductionRestrict σ ν (P.normalizedInductionTranslation σ ν (k : G) F) =
        T (P.normalizedInductionRestrict σ ν F) := by
    apply Lp.ext
    refine (P.coeFn_normalizedInductionRestrict σ ν _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving
      (P.normalizedInductionRestrict σ ν F) h).symm
    have hF := h.quasiMeasurePreserving.ae_eq_comp (P.coeFn_normalizedInductionRestrict σ ν F)
    filter_upwards [hF] with z hz
    exact hz.symm
  have hNormEmbed (F : P.normalizedInductionSmooth σ ν) :
      ‖L (P.normalizedInductionEmbed σ ν F)‖ = ‖P.normalizedInductionEmbed σ ν F‖ := by
    change ‖(P.normalizedInduction σ ν).action (k : G) (P.normalizedInductionEmbed σ ν F)‖ = _
    rw [P.normalizedInduction_action_embed]
    change ‖P.normalizedInductionRestrict σ ν (P.normalizedInductionTranslation σ ν (k : G) F)‖ =
      ‖P.normalizedInductionRestrict σ ν F‖
    rw [hRestrict, T.norm_map]
  have hNorm : (fun z => ‖L z‖) = fun z => ‖z‖ :=
    (P.denseRange_normalizedInductionEmbed σ ν).equalizer L.continuous.norm continuous_norm
      (funext hNormEmbed)
  exact (LinearMap.norm_map_iff_inner_map_map L).mp (congrFun hNorm) x y

end Langlands.RealReductive
