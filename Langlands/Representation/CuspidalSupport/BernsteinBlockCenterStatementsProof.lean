import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterStatementsReduction
import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsProof

/-! # Noetherianity and indecomposability of Bernstein blocks

Renard VI.10.4, Corollary and Remark 3. The proof applies
`bernsteinBlockCenterStatements_of_centerFunctions` to the Theorem of VI.10.4 (first
sentence), `bernsteinBlockCenterFunctions`.
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- For every cuspidal datum `a` of a standard family, the centre of its Bernstein block is
Noetherian and every two-factor decomposition of the block has a factor containing only
zero objects (Renard VI.10.4, Corollary and Remark 3). -/
theorem bernsteinBlockCenterStatements : BernsteinBlockCenterStatements.{uF, uV} :=
  bernsteinBlockCenterStatements_of_centerFunctions.{uF, uV}
    bernsteinBlockCenterFunctions.{uF, uV}

end Langlands.CuspidalSupport
