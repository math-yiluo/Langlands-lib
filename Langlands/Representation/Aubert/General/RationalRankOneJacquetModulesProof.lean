import Langlands.Representation.Aubert.General.RationalRankOneJacquetDetectionReduction
import Langlands.Representation.Aubert.General.RationalCuspidalJacquetFactorProof

/-! # The actual rational rank-one Jacquet pattern: proof -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- The Jacquet pattern of a reducible maximal-Levi irreducible cuspidal
induction on the actual standard rational-point families (the Jacquet-module
step in Aubert's proof of Corollaire 1.10 (b)). For every specified normalizer
lift `n` of the longest representative and every self-normalization witness,
`i_J σ` has two actual irreducible constituents `ρ₊`, `ρ₋` in an actual short
exact sequence, with `r_J ρ₊ ≅ σ`, `r_J ρ₋ ≅ (conjugationFunctor n⁻¹).obj σ`
and zero Jacquet modules of both at every other proper standard subset.
The proof applies the reduction `rationalRankOneJacquetModules_of_extraction`
from cuspidal Jacquet-factor extraction to the extraction theorem
`rationalCuspidalJacquetFactorExtraction`. -/
theorem rationalRankOneJacquetModules :
    RationalRankOneJacquetModulesStatement.{u, v} :=
  rationalRankOneJacquetModules_of_extraction.{u, v}
    rationalCuspidalJacquetFactorExtraction.{u, v}

end Langlands.Aubert.General.RationalPointFamily
