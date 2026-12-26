import Langlands.Stabilization.Geometric.UnipotentCoefficientExtractionReduction
import Langlands.Stabilization.Geometric.UnipotentLocalizationProof

/-! # Extraction of the unipotent coefficients at `V = S` -/

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- Localization at `q` separates the central translates in the two unipotent sums. -/
theorem unipotentCoefficientExtraction
    (F : Type u) [Field F] [NumberField F] [DecidableEq (Place F)] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
    (T : GeometricTests ζ S) (D : DistributionBasis ζ S T) (C : CoefficientFamilies.{u,v,w,r} D)
    (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)
    (hζ : Q.TrivialOnTorusKernel Z S ζ) (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    (hcompact : T.CompactModTorus) (hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩) :
    UnipotentCoefficientExtractionStatement F G Z ζ S T D C Q hT hζ q hq hcompact hcut :=
  unipotentCoefficientExtraction_of_localization C hζ
    (unipotentLocalization F G Z ζ S T D Q hT q hq hcompact hcut)

end Langlands.Stabilization.Geometric
