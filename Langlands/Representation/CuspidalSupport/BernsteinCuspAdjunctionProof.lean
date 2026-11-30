import Langlands.Representation.CuspidalSupport.BernsteinCuspAdjunctionAssembly
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof

/-! # Renard VI.7.2, second Lemma: the functors `R ⊣ I` of the Bernstein decomposition

The reduction `bernsteinCuspAdjunction_of_wholeDecomposition` derives the second Lemma of
Renard VI.7.2 from the VI.3.5 decomposition `M(M) = M(M)_sc × M(M)_ind` at carrier universe
`max uF uV`; `rationalWholeCuspidalCategoryDecomposition` proves that decomposition at every
carrier universe.
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.7.2, second Lemma, for the actual standard family at carrier universe
`max uF uV`: every inclusion `M(M_J)_sc → M(M_J)` has a left adjoint, and for every choice of
such left adjoints the functor `R : V ↦ (r_{P_J}^G(V)_sc)_J` is left adjoint to
`I : (ρ_J)_J ↦ ∐_J i_{P_J}^G(ρ_J)`, `R` is faithful, exact and preserves finite type, `I` is
faithful and exact, and every unit morphism `V → IR(V)` is injective. The field universe `uF`
and the universe `uV` are independent. -/
theorem bernsteinCuspAdjunction : BernsteinCuspAdjunctionStatement.{uF, uV} :=
  bernsteinCuspAdjunction_of_wholeDecomposition
    rationalWholeCuspidalCategoryDecomposition.{uF, max uF uV}

end Langlands.CuspidalSupport
