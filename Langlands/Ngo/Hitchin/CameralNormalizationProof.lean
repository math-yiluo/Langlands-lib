import Langlands.Ngo.Hitchin.CameralNormalizationReduction
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalizationProof

universe u

namespace Langlands.Ngo.Hitchin

/-- On the generically regular open, the cameral family is a generically étale
curve cover and its equivariant simultaneous normalizations have a finite type
fine moduli scheme bijective on geometric points over that open. -/
theorem cameralNormalizationRepresentability : CameralNormalizationStatement.{u} :=
  cameralNormalization_of_relativeEquivariantNormalization
    Langlands.AlgebraicGeometry.relativeEquivariantNormalization

end Langlands.Ngo.Hitchin
