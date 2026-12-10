import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.PositiveCartanChamber

/-!
# Compact conjugation into a minimal positive chamber

A dagger-fixed Lie algebra element can be conjugated by the maximal compact
subgroup into the closed positive chamber of any minimal parabolic pair.
-/

noncomputable section

namespace Langlands.RealReductive

open private adjoint_mem_pSpace trace_max_conditions from
  Langlands.Representation.RealReductive.PositiveCartanChamber

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The compact adjoint orbit of a dagger-fixed vector meets the closed positive
chamber of a minimal pair. -/
def MinimalPositiveChamberConjugationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P₀ : ParabolicPair R), P₀.IsMinimal →
  ∀ X : R.lieAlgebra, R.dagger (X : 𝔸) = X →
    ∃ (k : R.maximalCompact) (H : P₀.splitPart), R.ad (k : G) X = (H : 𝔸) ∧
      ∀ α ∈ P₀.positiveRoots, 0 ≤ α H

theorem minimalPositiveChamberConjugation : MinimalPositiveChamberConjugationStatement R := by
  intro P₀ hMinimal X hX
  let D : R.lieAlgebra := ⟨P₀.regular, P₀.splitPart_le P₀.regular_mem⟩
  have hD : D ∈ R.pSpace := R.mem_pSpace.mpr (P₀.dagger_eq P₀.regular P₀.regular_mem)
  let F (k : R.maximalCompact) := involutionTraceForm R.dagger (R.adjoint (k : G) X : 𝔸) D
  have hCont : Continuous F := by
    have hUnits : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
      R.isClosedEmbedding.continuous.comp continuous_subtype_val
    have hAd : Continuous (fun k : R.maximalCompact => (R.adjoint (k : G) X : 𝔸)) := by
      simp only [R.coe_adjoint_apply]
      exact ((Units.continuous_val.comp hUnits).mul continuous_const).mul
        (Units.continuous_val.comp hUnits.inv)
    exact (((involutionTraceForm R.dagger).flip (D : 𝔸)).continuous_of_finiteDimensional).comp hAd
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨k, _, hk⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ : Set R.maximalCompact).Nonempty)
    hCont.continuousOn
  let T := R.adjoint (k : G) X
  have hT : T ∈ R.pSpace := adjoint_mem_pSpace R k (R.mem_pSpace.mpr hX)
  have hMax (j : R.maximalCompact) : involutionTraceForm R.dagger (R.adjoint (j : G) T : 𝔸) D ≤
      involutionTraceForm R.dagger (T : 𝔸) D := by
    have hm : F (j * k) ≤ F k := hk (show j * k ∈ Set.univ from trivial)
    simpa only [F, T, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply] using hm
  obtain ⟨hComm, hSigns⟩ := trace_max_conditions R T D hT hD hMax
  have hReg : P₀.regular * (T : 𝔸) = (T : 𝔸) * P₀.regular := by
    have hLie := congrArg Subtype.val hComm
    change (T : 𝔸) * P₀.regular - P₀.regular * (T : 𝔸) = 0 at hLie
    exact (sub_eq_zero.mp hLie).symm
  let H : P₀.splitPart := ⟨T, hMinimal T T.property (R.mem_pSpace.mp hT)
    (P₀.regular_spec T T.property hReg)⟩
  refine ⟨k, H, ?_, fun α hα => ?_⟩
  · change R.ad (k : G) X = (R.adjoint (k : G) X : 𝔸)
    rw [R.ad_apply, R.coe_adjoint_apply]
  · obtain ⟨Y, hY, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
    obtain ⟨hYLie, hYEig⟩ := P₀.mem_rootSpace.mp hY
    let Z : R.lieAlgebra := ⟨Y, hYLie⟩
    exact hSigns Z (α H) (α P₀.regularElement) (fun h => hY0 (congrArg Subtype.val h))
      (Subtype.ext (hYEig H)) (Subtype.ext (hYEig P₀.regularElement)) hα.2

end Langlands.RealReductive
