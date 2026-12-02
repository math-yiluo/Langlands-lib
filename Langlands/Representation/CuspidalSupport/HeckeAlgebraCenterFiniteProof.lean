import Langlands.Representation.CuspidalSupport.HeckeCenterReduction
import Langlands.Representation.CuspidalSupport.FiniteTypeCenterAdmissibleProof

/-! # Renard VI.10.7, Corollary: the Hecke algebra of a compact open subgroup is finite over
the Bernstein centre

The theorem `heckeAlgebraCenterFinite` proves `HeckeAlgebraCenterFiniteStatement` with no
premise. It applies the algebraic reduction
`heckeAlgebraCenterFinite_of_finiteTypeCenterAdmissible` (module `HeckeCenterReduction`)
to the VI.10.7 Theorem `finiteTypeCenterAdmissible` (module
`FiniteTypeCenterAdmissibleProof`), taken with field and carrier universes both `u`.
-/

universe u

namespace Langlands.Aubert.General.RepresentedParabolic

/-- **Renard VI.10.7, Corollary.** For a connected reductive group `G` over a
nonarchimedean local field and a compact open subgroup `K` of `G(F)`, the Hecke algebra
`H(G, K)` (the level Hecke algebra `LevelHeckeAlgebra ℂ K`) is a finitely generated module
over the centre `ℨ(G)` of the category of smooth representations acting on `𝒟(G/K)`, every
element of `ℨ(G)` acts on `H(G, K)` by left multiplication by a central element, and
`H(G, K)` is a finitely generated module over its centre. -/
theorem heckeAlgebraCenterFinite : HeckeAlgebraCenterFiniteStatement.{u} :=
  heckeAlgebraCenterFinite_of_finiteTypeCenterAdmissible.{u}
    finiteTypeCenterAdmissible.{u, u}

end Langlands.Aubert.General.RepresentedParabolic
