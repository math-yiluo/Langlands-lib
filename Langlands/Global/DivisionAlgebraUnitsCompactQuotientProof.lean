import Langlands.Global.DivisionAlgebraUnitsCompactQuotientStatement
import Langlands.Global.AdelicSpringerCentralCompactnessProof
import Langlands.Global.AdelicNormOneCompactCover
import Langlands.Global.AdelicRestrictionSplitCentreQuotient
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.FiniteAlgebraDivisionSplitTorusCentral

/-! # Compactness of the adelic quotients of the units of a central division algebra -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus

/-- For a finite-dimensional central division algebra `A` over a number field `E` whose unit
group scheme `G` is connected reductive, the norm-one quotient `G(E) \ G(𝔸_E)¹`, the canonical
quotient `A_G G(E) \ G(𝔸_E)`, and each positive-torus quotient of `G(𝔸_E)` for a central split
torus with injective, finite-index character restriction are compact. -/
theorem divisionAlgebraUnitsCompactQuotient : DivisionAlgebraUnitsCompactQuotientStatement := by
  intro E A _ _ _ _ _ _ _ hdiv G hG
  have : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
  have hs := RestrictionSplitCentre.isSplitComponent_canonicalComponent E G
  have hc : IsCentral (RestrictionSplitCentre.canonicalComponent E G) := hs.1.2
  have hmax : IsMaximalSplitTorus (RestrictionSplitCentre.canonicalComponent E G) :=
    FiniteAlgebraUnits.isMaximalSplitTorus_of_isSplitComponent _ hdiv hs
  have h1 : CompactSpace (NormOneRationalQuotient E G) :=
    HasCompactNormOneRationalCover.compactSpace
      (AdelicSiegelFactors.centralSplitCompactQuotient E G hG _ _ hmax hc)
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
    let := Fintype.ofFinite I
    have hi := RestrictionSplitCentre.canonical_characterRestrict_injective E G
      centralSplitTorusCharacter hG
    have := RestrictionSplitCentre.canonical_finiteIndex E G hG
    exact (RestrictionSplitCentre.normOneQuotientHomeomorph E G hi
      (RestrictionSplitCentre.canonicalSubgroup_eq_imageSubgroup E G) I e hc).compactSpace
  · intro T i hi _ I _ e hic
    exact (positiveQuotientHomeomorph E G T i hi I e hic).compactSpace

end Langlands.Global
