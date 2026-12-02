import Langlands.Representation.CuspidalSupport.BernsteinHeckeIdealReduction
import Langlands.Representation.CuspidalSupport.BernsteinDecompositionProof

/-! # Central idempotents and the Hecke algebra decomposition (Renard VI.7.4), proof

The two assertions of Renard VI.7.4 for the actual standard cuspidal data of a standard family
of a connected reductive group over a nonarchimedean local field: the central idempotents
`e_𝔰` projecting onto the Bernstein blocks, with `Id = ∑_𝔰 e_𝔰` vectorwise, and the
decomposition of the Hecke algebra into the two-sided ideals `e_𝔰 ∗ H(G)`, each block being
equivalent to the nondegenerate modules over its ideal. The proof applies the published
reductions of both assertions to the published Bernstein decomposition theorem (VI.7.2), at the
two carrier universes the assertions use.
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.7.4, first paragraph: the central idempotents `e_𝔰` of the category of smooth
representations with carriers in `Type uV`, the identity on the block `M(G)_𝔰`, zero on the
other blocks, with `∑ᶠ 𝔰, e_𝔰 v = v` for every vector `v`. -/
theorem bernsteinCentralIdempotent : BernsteinCentralIdempotentStatement.{uF, uV} :=
  bernsteinCentralIdempotent_of_decomposition bernsteinDecomposition.{uF, uV}

/-- Renard VI.7.4, decomposition of the Hecke algebra: for block projectors `e_𝔰` at carriers
in `Type (max uF uV)`, the images `e_𝔰 ∗ H(G)` are two-sided ideals, `H(G)` is their internal
direct sum, and each block is equivalent to the nondegenerate modules over its ideal by
restriction of the Hecke action. -/
theorem bernsteinHeckeIdealDecomposition :
    BernsteinHeckeIdealDecompositionStatement.{uF, uV} :=
  bernsteinHeckeIdealDecomposition_of_decomposition bernsteinDecomposition.{uF, max uF uV}

/-- Renard VI.7.4: both assertions, with the field universe `uF` and the carrier universe `uV`
arbitrary and independent. -/
theorem bernsteinCentralIdempotentStatements :
    BernsteinCentralIdempotentStatements.{uF, uV} :=
  ⟨bernsteinCentralIdempotent, bernsteinHeckeIdealDecomposition⟩

end Langlands.CuspidalSupport
