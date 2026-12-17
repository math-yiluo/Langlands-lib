import Langlands.Ngo.Hitchin.DeltaExtension
import Langlands.AlgebraicGeometry.FibrewiseDefectExtensionProof

/-! # Extending the field of a geometric cameral parameter -/

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

/-- Extending the field of a geometric parameter preserves the cameral defect. -/
theorem cameralDeltaExtensionInvariant : CameralDeltaExtensionInvariantStatement := by
  intro B X _ _ A T C π _ rs Wₛ ρ hπ a W _ _ D _ _ φ P _ F L _ _ _ κ
  have : Finite (SemidirectProduct W D φ) :=
    Finite.of_equiv (W × D) SemidirectProduct.equivProd.symm
  exact fibrewiseDefectExtensionInvariant _ _
    ((splitCameralCover X P π (regularParameter X rs a)).hom ≫
      Limits.pullback.fst (regularBase X rs a).hom X.hom) _
    (splitCameralFamilyAction X rs a ρ π hπ P F) L κ

end Langlands.Ngo.Hitchin
