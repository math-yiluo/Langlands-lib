import Langlands.Automorphic.GroupSchemeCompactQuotientL2DecompositionStatement
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientStatement
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Analysis.HilbertSumTransport

/-! # Hilbert sum decomposition of the canonical `L²([G])` for a compact quotient

Let `G` be a connected reductive group over a number field `F` whose positive rational quotient
for the canonical split component is compact. Assuming the Library statement
`GroupSchemeCompactQuotientL2DecompositionStatement` (Hilbert sum decomposition of `L²` of a
compact positive rational quotient), the canonical `L²([G])` with the right regular
representation `canonicalL2RightAction` is a Hilbert sum of irreducible closed invariant
subspaces (`exists_isHilbertSum_irreducible_canonicalL2`).
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.Analysis
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Automorphic.CanonicalL2

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- If the positive rational quotient of `G(𝔸_F)` for the canonical split component of `G` is
compact, then, given the Hilbert sum decomposition of `L²` of compact positive rational
quotients, the canonical `L²([G])` is a Hilbert sum of irreducible closed invariant subspaces for
the right regular representation. -/
theorem exists_isHilbertSum_irreducible_canonicalL2
    (hdec : GroupSchemeCompactQuotientL2DecompositionStatement.{0})
    (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive G)
    (hcpt : CompactSpace (PositiveRationalQuotient F G (canonicalTorus F G)
      (canonicalComponent F G))) :
    ∃ (J : Type) (P : J → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      (∀ i, IsIrreducibleSubrepresentation (canonicalL2RightAction F G hCST hG) (P i)) ∧
      IsHilbertSum ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ) := by
  have := canonical_finiteIndex F G hG
  have := AdelicGroupPoints.normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  have hs := isSplitComponent_canonicalComponent F G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  have : Fintype I := Fintype.ofFinite I
  have hi := canonical_characterRestrict_injective F G hCST hG
  obtain ⟨-, A, hA, hsum, -⟩ :=
    hdec F G (canonicalTorus F G) (canonicalComponent F G) hi I e hs.1.2 hcpt
  let Φ := canonicalL2Equiv F G
  let hR := haarQuotientMeasureRightInvariant F G (canonicalTorus F G) (canonicalComponent F G)
    hi I e hs.1.2
  let ρ := quotientL2RightAction F G (canonicalTorus F G) (canonicalComponent F G)
    (positiveRationalQuotientHaarMeasure F G (canonicalTorus F G) (canonicalComponent F G)) hR
  have hΦ : ∀ (g : AdelicGroupPoints F G) x,
      Φ (ρ g x) = canonicalL2RightAction F G hCST hG g (Φ x) :=
    fun g x => canonicalL2Equiv_rightAction F G hCST hG hR g x
  refine ⟨A, fun P => (P.1).map (Φ.toLinearEquiv : _ →ₗ[ℂ] _), ?_, ?_⟩
  · intro P
    obtain ⟨hne, hcl, hinv, hirr⟩ := hA P.1 P.2
    have hP : IsIrreducibleSubrepresentation ρ P.1 :=
      ⟨hcl, hne, fun g x hx => hinv g x hx, fun W hW hWcl hWinv =>
        hirr W hW hWcl fun g x hx => hWinv g x hx⟩
    exact IsIrreducibleSubrepresentation.map_linearIsometryEquiv Φ hΦ hP
  · exact isHilbertSum_map_linearIsometryEquiv Φ (fun P : A => P.1)
      (fun P => (hA P.1 P.2).2.1) hsum

section Division

variable (E A : Type) [Field E] [NumberField E] [Ring A] [Nontrivial A] [Algebra E A]
  [FiniteDimensional E A] [Algebra.IsCentral E A]

local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

/-- The compactness theorem for division units applies to their canonical split component. -/
theorem compactSpace_divisionCanonicalPositiveQuotient
    (hcompact : DivisionAlgebraUnitsCompactQuotientStatement)
    (hdivision : ∀ a : A, a ≠ 0 → IsUnit a) (hD : IsConnectedReductive D) :
    CompactSpace (PositiveRationalQuotient E D (canonicalTorus E D)
      (canonicalComponent E D)) := by
  let : (characterRestrict (canonicalComponent E D)).range.FiniteIndex :=
    canonical_finiteIndex E D hD
  have hs := isSplitComponent_canonicalComponent E D
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  exact (hcompact E A hdivision hD).2.2 (canonicalTorus E D) (canonicalComponent E D)
    (canonical_characterRestrict_injective E D centralSplitTorusCharacter hD) I e hs.1.2

end Division

end Langlands.Automorphic.CanonicalL2
