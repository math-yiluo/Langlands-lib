import Langlands.Representation.Archimedean.HarishChandraExponentialSliceRegularity
import Langlands.Representation.Archimedean.HarishChandraFixedSliceForm
import Langlands.Representation.Archimedean.RealToralCartan
import Langlands.Representation.Archimedean.RegularAdjointFixedAbelian

noncomputable section

open Filter LieAlgebra LieSubalgebra MeasureTheory Module Set
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "F(" g ")" => realAdjointFixedSubalgebra I g
local notation "D(" g ")" => conjugationDifference I g

open private dense_fixedLieRegular from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceRegularity
open private isCompl_adjoint_fixed from Langlands.Representation.Archimedean.HarishChandraFixedSliceForm

set_option maxHeartbeats 1500000 in
/-- The minimum generalized adjoint fixed dimension of a Harish-Chandra
    class group is the rank of its real Lie algebra. -/
theorem adjointGeneralizedFixedDimension_eq_lieRank_of_isHarishChandraRegular
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {g : G} (hg : IsHarishChandraRegular I g) :
    adjointGeneralizedFixedDimension I g = LieAlgebra.rank ℝ 𝔤 := by
  let F₁ := F((1 : G))
  have hD₁ : D((1 : G)) = 0 := by
    simp [conjugationDifference, groupTangentConjugation_one]
    exact sub_self _
  have hsplit : IsCompl (LinearMap.range (D((1 : G)))) (LinearMap.ker (D((1 : G)))) := by
    rw [hD₁, LinearMap.range_zero, LinearMap.ker_zero]
    exact isCompl_bot_top
  have hF₁ : F₁ = adjointCentralizer (K := ℝ) (0 : 𝔤) := by
    ext z
    change (groupTangentConjugation I (1 : G) : E →L[ℝ] E) z - z = 0 ↔ ⁅(0 : 𝔤), z⁆ = 0
    simp [groupTangentConjugation_one]
    exact sub_self (z : E)
  have h0 : (ad ℝ 𝔤 0).IsSemisimple := by
    rw [map_zero]
    exact Module.End.isSemisimple_zero
  have hRank : LieAlgebra.rank ℝ F₁ = LieAlgebra.rank ℝ 𝔤 := by
    rw [hF₁]
    exact lieRank_adjointCentralizer h0
  have hloc := eventually_isHarishChandraRegular_translatedCentralizerExponential_of_harishChandraClass
    I hclass μ 1 hsplit
  have hdim := eventually_adjointGeneralizedFixedDimension_translatedCentralizerExponential I 1 hsplit
  obtain ⟨U, hU, hUo, hU₀⟩ := mem_nhds_iff.mp (hloc.and hdim)
  obtain ⟨X, hX, hXU⟩ := (dense_fixedLieRegular I (1 : G)).exists_mem_open hUo ⟨0, hU₀⟩
  let b := translatedCentralizerExponential I (1 : G) X
  have hb : IsHarishChandraRegular I b := (hU hXU).1.mpr hX
  calc
    adjointGeneralizedFixedDimension I g = adjointGeneralizedFixedDimension I b :=
      le_antisymm (hg b) (hb g)
    _ = finrank ℝ (engel ℝ X) := (hU hXU).2
    _ = LieAlgebra.rank ℝ F₁ := (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℝ X).mp hX
    _ = LieAlgebra.rank ℝ 𝔤 := hRank

/-- The ordinary fixed Lie algebra at a regular group element has
    dimension equal to the Lie rank. -/
theorem finrank_realAdjointFixedSubalgebra_of_isHarishChandraRegular
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {g : G} (hg : IsHarishChandraRegular I g) :
    finrank ℝ (F(g)) = LieAlgebra.rank ℝ 𝔤 := by
  have hsplit := (hasSplitAbelianAdjointFixedSpace_of_isHarishChandraRegular I hclass μ g hg).1
  have hsplit' : IsCompl (LinearMap.range (D(g⁻¹))) (LinearMap.ker (D(g⁻¹))) := by
    rwa [range_conjugationDifference_inv, ker_conjugationDifference_inv]
  have hK : (F(g)).toSubmodule = LinearMap.ker (D(g⁻¹)) := by
    unfold realAdjointFixedSubalgebra conjugationDifference
    rw [inv_inv]
    rfl
  have hGen : finrank ℝ (Module.End.maxGenEigenspace (D(g⁻¹)) 0) =
      adjointGeneralizedFixedDimension I g := by
    simpa only [inv_inv] using finrank_maxGenEigenspace_conjugationDifference_zero I g⁻¹
  change finrank ℝ (F(g)).toSubmodule = _
  rw [hK, ← maxGenEigenspace_zero_eq_ker_of_isCompl_range_ker _ hsplit']
  exact hGen.trans (adjointGeneralizedFixedDimension_eq_lieRank_of_isHarishChandraRegular I hclass μ hg)

/-- A fixed Lie algebra element of minimal ambient Engel dimension. -/
def fixedCartanParameter (g : G) : F(g) := minimumEngelElement (F(g))

set_option maxHeartbeats 1500000 in
/-- The fixed Lie algebra of a regular group element is a real toral
    Cartan subalgebra and the chosen Cartan parameter is regular. -/
theorem realAdjointFixedSubalgebra_cartan_of_isHarishChandraRegular
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {g : G} (hg : IsHarishChandraRegular I g) :
    IsToralLieSubalgebra (F(g)) ∧ (F(g)).IsCartanSubalgebra ∧
      LieAlgebra.IsRegular ℝ (fixedCartanParameter I g : 𝔤) ∧
      adjointCentralizer (K := ℝ) (fixedCartanParameter I g : 𝔤) = F(g) := by
  let : IsKilling ℝ (𝔤 ⧸ center ℝ 𝔤) := isKilling_centerQuotient hclass.1
  let e := groupTangentConjugationLieEquiv I g
  have hsplit := hasSplitAbelianAdjointFixedSpace_of_isHarishChandraRegular I hclass μ g hg
  have hF : (F(g)).toSubmodule = LinearMap.ker (D(g)) := by
    rw [← ker_conjugationDifference_inv I g]
    unfold realAdjointFixedSubalgebra conjugationDifference
    rw [inv_inv]
    rfl
  have hab (x y : lieEquivFixedSubalgebra e) : ⁅x, y⁆ = 0 := by
    apply Subtype.ext
    have hx : (x : 𝔤) ∈ (F(g)).toSubmodule := x.2
    have hy : (y : 𝔤) ∈ (F(g)).toSubmodule := y.2
    rw [hF] at hx hy
    exact hsplit.2 x y hx hy
  have htoral : IsToralLieSubalgebra (F(g)) :=
    isToralLieSubalgebra_lieEquivFixedSubalgebra e (isCompl_adjoint_fixed I g hsplit.1) hab
  have hd := finrank_realAdjointFixedSubalgebra_of_isHarishChandraRegular I hclass μ hg
  exact ⟨htoral, isCartanSubalgebra_of_isToral_of_finrank_eq_rank (F(g)) htoral hd,
    minimumEngelElement_regular_of_isToral_of_finrank_eq_rank (F(g)) htoral hd⟩

end Langlands.Archimedean
