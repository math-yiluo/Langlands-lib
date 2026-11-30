import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Global.AdelicIntertwiningAutomorphyProof
import Langlands.Global.AdelicIntertwiningFiniteSpanReduction

/-! # Finite span of regular adelic intertwining values -/

universe u

namespace Langlands.Global

/-- For a fixed automorphic input, all sufficiently regular intertwining values lie in the
span of one finite family of automorphic forms on the target parabolic quotient. -/
theorem intertwiningFiniteSpan : IntertwiningFiniteSpanStatement.{u} :=
  intertwiningFiniteSpan_of_uniformAutomorphy intertwiningUniformAutomorphy
    Langlands.Automorphic.GroupSchemeFunctions.parabolicHarishChandraFiniteness

end Langlands.Global
