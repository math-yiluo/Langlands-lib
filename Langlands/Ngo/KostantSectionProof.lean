import Langlands.Ngo.KostantRestriction
import Langlands.Ngo.KostantRetraction
import Langlands.Ngo.KostantSection
import Langlands.Ngo.PrincipalBorelProof
import Langlands.Ngo.ToralPolynomialityProof
import Langlands.Ngo.ToralJacobianProof

/-! # The split Kostant section -/

universe u

namespace Langlands.Ngo

/-- The characteristic map restricts to an isomorphism on the principal affine slice. -/
theorem kostantSection : KostantSectionStatement.{u} := by
  intro k _ G _ p hc χ hχ
  obtain ⟨e, he, hmap⟩ := hχ
  obtain ⟨c, hc'⟩ := Kostant.sliceMap_bijective p principalBorelDecomposition
    toralPolynomiality toralJacobian hc e he
  exact Kostant.existsUnique_isKostantSection_of_bijective p c hc' ⟨e, he, hmap⟩

end Langlands.Ngo
