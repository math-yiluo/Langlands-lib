import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonAdjacentSlice
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardEqualInversions

/-! # Equal-inversion injectivity for complex singleton lists -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape

set_option backward.isDefEq.respectTransparency false

/-- For irreducible admissible tempered complex singleton blocks, every regular normalized
value for an exchange of reordered blocks is injective when all real inversion differences
vanish. -/
def ComplexSingletonEqualInversionsInjectivity : Prop :=
  ∀ (a : ℂˣ) (n : ℕ) (π : Blocks ℂ (singletons n)),
    (∀ l, (π l).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π l)) →
    NormalizedValueInjectiveOnEqualInversionReorderings complexParameterSystem a π

/-- Length-additive adjacent exchanges give injectivity for an equal-inversion permutation. -/
theorem complexSingletonEqualInversionsInjectivity : ComplexSingletonEqualInversionsInjectivity := by
  intro a n π hπ
  choose d hmem _ using fun l => exists_complexCharacterData_of_block (π l) (hπ l).1
  have hd : IsBlockParameters complexParameterSystem π (fun l => [d l]) := fun l =>
    isComplexLanglandsParameter_singleton_of_mem _ _ (hmem l)
  have htemp := (complexBlockParameters_tempered (fun l => (hπ l).1) (fun l => (hπ l).2) hd).2
  have hhol : NormalizedHolomorphicOnReorderings complexParameterSystem a π :=
    complexDiscreteSeriesClosedConeHolomorphy a n (singletons n) π (fun l =>
      ⟨(hπ l).1, _, d l, hd l, htemp l (d l) (by simp), rfl⟩)
  apply normalizedValue_injective_onReorderings_of_adjacent hπ hhol complexTemperedLengthAdditiveValueComposition
  intro ρ i j hij s hs
  have hσ : ∀ ij ∈ permutationInversions n (Equiv.swap i j), 0 ≤ (s ij.1 - s ij.2).re := by
    rw [permutationInversions_adjacentSwap hij]
    intro ij h
    obtain rfl := Finset.mem_singleton.mp h
    exact hs.ge
  obtain ⟨P, hP, hPs⟩ := hhol ρ (Equiv.swap i j) s hσ
  have hA : IsNormalizedValue complexParameterSystem a (adjacentPerm i j)
      (permutedBlocks ρ π : Blocks ℂ (singletons n)) s (P.value s) := ⟨P, hP, hPs, rfl⟩
  exact ⟨P.value s, hA, complexSingletonAdjacentBoundaryInjectivity a n (permutedBlocks ρ π)
    (fun l => hπ (ρ⁻¹ l)) i j hij.symm s hs (P.value s) hA⟩

end Langlands.NormalizedIntertwining.Archimedean
