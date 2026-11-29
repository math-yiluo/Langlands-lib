import Langlands.GroupScheme.Rational.LeviWeylPositiveRootComplementStatement
import Langlands.GroupScheme.Rational.StandardParabolicRootTripleProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.RelativeWeylCoxeterAssembly
import Langlands.GroupScheme.Rational.UnipotentRootSubsetCocharacterProof

/-! # Preservation of the complement of the Levi positive roots -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- The Levi Weyl subgroup fixes the pairing with the standard Levi
cocharacter, whose positive locus is the complement in question. -/
theorem leviWeylPositiveRootComplement : LeviWeylPositiveRootComplementStatement.{u} := by
  intro k _ G hG T i hi
  have := hG.isAffineHom
  have := hi.isSplitSubtorus.mono
  intro R hR ν hν J hJ w hw
  have hroot := relativeRootSystem k G hG T i hi
  have hT := hi.isSplitSubtorus.1
  obtain ⟨ζ, hζ⟩ := (standardCocharacter k G hG T i hi ν hν J hJ).1
  have hLeviRoots :=
    (StandardRootTriple.standard_sets_pairing hR hroot hT hν hJ hζ).2
  have hLevi := ((standardCocharacter k G hG T i hi ν hν J hJ).2 ζ hζ).2.1
  obtain ⟨n, hn, rfl⟩ := (mem_standardRelativeWeylGroup_iff i ν).1 hw
  change (n : rationalPoints G) ∈ (standardLevi i ν J).carrier (Over.mk (𝟙 _)) at hn
  rw [hLevi] at hn
  dsimp only
  intro α hα
  obtain ⟨⟨hαR, hαpos⟩, hαnot⟩ := hα
  have hnonneg := hζ.pairing_nonneg_of_positive i ν ⟨hR.subset_relativeRoots hαR, hαpos⟩
  have hne : latticePairing T α ζ ≠ 0 := by
    intro hzero
    apply hαnot
    rw [hLeviRoots]
    exact ⟨hαR, hzero⟩
  have himageR : weylAction i n α ∈ R :=
    hR.mapsTo_relativeWeylCharacterAction (QuotientGroup.mk n) hαR
  have himagePos : 0 < latticePairing T (weylAction i n α) ζ := by
    rw [latticePairing_weylAction_of_mem_dynamicCentralizer i n hn α]
    exact lt_of_le_of_ne hnonneg hne.symm
  change weylAction i n α ∈ positiveRootSubset R ν \ standardLeviRootSubset R J
  refine ⟨⟨himageR, StandardRootTriple.positive_of_pairing_pos hroot hT hν hζ
    (hR.subset_relativeRoots himageR) himagePos⟩, ?_⟩
  rw [hLeviRoots]
  exact fun h => (ne_of_gt himagePos) h.2

end Langlands.GroupScheme
