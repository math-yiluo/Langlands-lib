import Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessReduction
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement
import Langlands.Automorphic.DivisionHeckeClassCommonLevelAssembly
import Langlands.Global.CompactQuotientFixedLevelFinitenessProof
import Langlands.Global.CompactQuotientArchimedeanIsotypicProof

/-! # Finiteness of the relative Hecke class on a division algebra from uniform levels at the places of `Ω`

Let `E` be a number field and `G' = Aˣ` the unit group of a central division algebra `A` over `E`.
The module reduces `DivisionAlgebraRelativeHeckeClassFinitenessStatement` to the single
proposition `DivisionOutsideComponentsPlaceLevelStatement`: a uniform level at each place of a
finite set `Ω` of finite places for the irreducible summands of `L²([G'])` with prescribed
spherical Hecke characters off `Ω` and prescribed archimedean component.

* `divisionOutsideComponentsCommonLevel_of_placeLevel` derives
  `DivisionOutsideComponentsCommonLevelStatement`, one open level in `G'(𝔸_{E,f})`, from the
  levels at the places of `Ω`, by `commonLevel_of_placeLevels`.
* `divisionAlgebraRelativeHeckeClassPlaceLevelReduction` proves
  `DivisionAlgebraRelativeHeckeClassPlaceLevelReductionStatement`, the implication from
  `DivisionOutsideComponentsPlaceLevelStatement` to the finiteness of the relative Hecke class.
  It applies `divisionAlgebraRelativeHeckeClassFinitenessReduction` to that common level and to
  the proved `compactQuotientFixedLevelFiniteness` and `compactQuotientArchimedeanIsotypic`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance divisionPlaceLevelUnitsIsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance divisionPlaceLevelUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

/-- **A common level from uniform levels at the places of `Ω`.** The uniform levels at the places
of `Ω` given by `DivisionOutsideComponentsPlaceLevelStatement` yield the common open level in
`G'(𝔸_{E,f})` of `DivisionOutsideComponentsCommonLevelStatement`. Apply
`commonLevel_of_placeLevels` to the set `𝒯` of irreducible subspaces with Hecke characters
`χ p hp` at the finite places `p ∉ Ω` and containing an intertwining isometric copy of `σ`. -/
theorem divisionOutsideComponentsCommonLevel_of_placeLevel
    (hP : DivisionOutsideComponentsPlaceLevelStatement) :
    DivisionOutsideComponentsCommonLevelStatement := by
  intro E iF iN r A iR iA iFD hcen hrank hdiv hG' Ω hΩ s χ H iH₁ iH₂ iH₃ σ hσ
  have hPv := @hP E iF iN r A iR iA iFD hcen hrank hdiv hG' Ω hΩ s χ H iH₁ iH₂ iH₃ σ hσ
  let 𝒯 : Set (Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) :=
    {T | Langlands.Analysis.IsIrreducibleSubrepresentation
        (RestrictionSplitCentre.canonicalL2RightAction E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
          centralSplitTorusCharacter hG') T ∧
      (∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ Ω),
        HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T (χ p hp)) ∧
      ∃ f : H →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))),
        (∀ x : H, f x ∈ T) ∧
        ∀ (g : InfiniteAdelicGroupPoints E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) (x : H),
          f (σ g x) =
            RestrictionSplitCentre.canonicalL2RightAction E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
              centralSplitTorusCharacter hG'
              (AdelicGroupPoints.ofInfinite E
                (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) g) (f x)}
  exact (commonLevel_of_placeLevels hG' Ω s 𝒯 (fun T hT => hT.1)
    (fun T hT p hp => ⟨χ p hp, hT.2.1 p hp⟩)
    (fun v hv => (hPv v hv).imp fun U hU => ⟨hU.1, fun T hT => hU.2 T hT.1 hT.2.1 hT.2.2⟩)).imp
    fun L hL => ⟨hL.1, fun T h₁ h₂ h₃ => hL.2 T ⟨h₁, h₂, h₃⟩⟩

/-- **Finiteness of the relative Hecke class from uniform levels at the places of `Ω`**: the
proposition that `DivisionOutsideComponentsPlaceLevelStatement` implies
`DivisionAlgebraRelativeHeckeClassFinitenessStatement`. -/
def DivisionAlgebraRelativeHeckeClassPlaceLevelReductionStatement : Prop :=
  DivisionOutsideComponentsPlaceLevelStatement →
    DivisionAlgebraRelativeHeckeClassFinitenessStatement

/-- The proof of `DivisionAlgebraRelativeHeckeClassPlaceLevelReductionStatement`: the common level
of `divisionOutsideComponentsCommonLevel_of_placeLevel`, the proved fixed-level finiteness on a
compact quotient and the proved archimedean isotypy are the three premises of
`divisionAlgebraRelativeHeckeClassFinitenessReduction`. -/
theorem divisionAlgebraRelativeHeckeClassPlaceLevelReduction :
    DivisionAlgebraRelativeHeckeClassPlaceLevelReductionStatement := fun hP =>
  divisionAlgebraRelativeHeckeClassFinitenessReduction
    (divisionOutsideComponentsCommonLevel_of_placeLevel hP)
    RestrictionSplitCentre.compactQuotientFixedLevelFiniteness
    RestrictionSplitCentre.compactQuotientArchimedeanIsotypic

end Langlands.Automorphic.DivisionHeckeClass
