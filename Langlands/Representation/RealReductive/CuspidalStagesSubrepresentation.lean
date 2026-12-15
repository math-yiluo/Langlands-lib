import Langlands.Representation.RealReductive.SmallestHilbertSubrepresentation
import Langlands.Representation.RealReductive.CartanFullLeviDiscreteSeries
import Langlands.Representation.RealReductive.InductionBasicProof
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueProof
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeInductionSubmodule

/-! # The unique irreducible subrepresentation of each outer induction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory ParabolicPair
open private isUnitary_of_temperedInducing from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {ν : P.ComplexDual}

/-- The Hermitian pairing transfers the largest proper submodule on the
positive side to a smallest nonzero submodule on the negative side. -/
theorem ParabolicPair.unique_subrepresentation_of_dual_data (hR : R.IsInnerType)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (hd : IsLanglandsData P σ (P.hermitianDualExponent ν)) :
    ∃! U, (P.normalizedInduction σ ν).IsIrreducibleSubrepresentation U := by
  let η := P.hermitianDualExponent ν
  let π := P.normalizedInduction σ ν
  let τ := P.normalizedInduction σ η
  have hu := isUnitary_of_temperedInducing P σ hd.1
  have ha := P.isAdmissible_normalizedInduction_of_isIrreducible σ ν hu hd.1.1
  have hb := P.isAdmissible_normalizedInduction_of_isIrreducible σ η hu hd.1.1
  obtain ⟨e, he⟩ := normalizedInductionHermitianPairing inductionBasicStatement
    normalizedInductionSmoothComparison hR P σ ν hu hd.1.1
  obtain ⟨_, _, _, ⟨W, _, hw, hmax⟩, _⟩ := langlandsQuotientUniqueFromInputs
    inductionBasicStatement (temperedOppositeIntertwining R) temperedOppositeCoefficientLimit
    hR P σ η hd
  obtain ⟨V, hn, hmin⟩ := hermitianPairingSmallestSubmodule π τ ha hb e he W hw hmax
  exact π.existsUnique_of_smallest_submodule ha V hn hmin

namespace CuspidalInductionSummands

variable {δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup}
  {d : CuspidalInductionStages P δ ν} (S : CuspidalInductionSummands d) (i : Fin S.count)

local notation "B" => d.refiningParabolic
local notation "L" => leviGroup (B)
local notation "π" => S.representation i

/-- The coefficient of the outer induction is the restriction to the zero Levi. -/
def outerCoefficient : HilbertRepresentation.{v, max v w} (B).zeroLeviSubgroup :=
  (π).restrictToZeroLevi (B)

theorem outerCoefficient_tempered :
    IsIrreducibleTemperedInducingRepresentation (B) (S.outerCoefficient i) := by
  refine ⟨⟨(S.irreducible i).1, ?_⟩, ?_⟩
  · intro W hc hw
    apply (S.irreducible i).2 W hc
    intro g x hx
    let m := (B).zeroLeviPart g
    let l : (B).leviSubgroup := ⟨m, m.property.1⟩
    have he : l * (B).splitPartExp ((B).splitCoord g) = g :=
      Subtype.ext ((B).zeroLeviPart_mul_splitPartExp g)
    rw [← he, map_mul]
    change (π).action l ((π).action ((B).splitPartExp ((B).splitCoord g)) x) ∈ W
    rw [S.trivialSplitAction]
    exact hw m x hx
  · obtain ⟨μ, hμ, ht⟩ := S.tempered i
    let : MeasurableSpace (L).zeroGroup := borel _
    let : BorelSpace (L).zeroGroup := ⟨rfl⟩
    let : MeasurableSpace (B).zeroLevi.zeroGroup := borel _
    let : BorelSpace (B).zeroLevi.zeroGroup := ⟨rfl⟩
    refine ⟨μ.map (B).leviZeroSliceEquiv, (B).leviZeroSliceEquiv.isHaarMeasure_map μ,
      fun g => (B).isUnitary_restrictToZeroLevi_of_isUnitaryOnZeroGroup (π) ht.1 g.val, ?_⟩
    intro p hp x hx y hy
    apply ((B).leviZeroSliceEquiv.toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff).mpr
    exact ht.2 p hp x (((B).mem_kFiniteVectors_restrictToZeroLevi_iff (π) x).mp hx)
      y (((B).mem_kFiniteVectors_restrictToZeroLevi_iff (π) y).mp hy)

theorem dual_data : IsLanglandsData (B) (S.outerCoefficient i)
    ((B).hermitianDualExponent d.refiningExponent) := by
  refine ⟨S.outerCoefficient_tempered i, ?_⟩
  intro α hα H hH
  rw [hermitianDualExponent_apply, Complex.neg_re, Complex.conj_re]
  exact neg_pos.mpr (d.negativeChamber α hα H hH)

theorem opposite_data : IsLanglandsData (B).opposite (S.outerCoefficient i) d.refiningExponent := by
  have h := (B).isLanglandsData_opposite_hermitianDual (S.dual_data i)
  have he : (B).hermitianDualExponent ((B).hermitianDualExponent d.refiningExponent) =
      d.refiningExponent := by
    apply LinearMap.ext
    intro H
    change -starRingEnd ℂ (-starRingEnd ℂ (d.refiningExponent H)) = d.refiningExponent H
    simp
  rw [he] at h
  exact h

/-- Uniqueness here is equality of subspaces in the induced Hilbert space. -/
theorem unique_subrepresentation (hR : R.IsInnerType) :
    ∃! U, (S.induce i).IsIrreducibleSubrepresentation U :=
  unique_subrepresentation_of_dual_data hR (S.outerCoefficient i) (S.dual_data i)

end CuspidalInductionSummands

end Langlands.RealReductive
