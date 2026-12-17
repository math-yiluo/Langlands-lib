import Langlands.Ngo.LinearSpringer.UnitsGenericIso
import Langlands.Ngo.LinearSpringer.UnitsLieColengthStatement
import Langlands.Ngo.LinearSpringer.GLPicardKernelStatement

/-! # `GLPicardKernelStatement` from the general kernel statement

`glPicardKernel_of` deduces the `gl_n` dimension formula from
`Langlands.GroupScheme.Loop.PicardKernelStatement`, the spectral order and normalization
statements and `UnitsLieColengthStatement` (Ngô 2010, Corollaire 3.8.3 and §3.6). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.LinearSpringer

/-- The general kernel statement, applied to `J → J♭`, gives the `gl_n` statement.
The generic isomorphism is `isIso_baseChange_unitsMap`, and the Lie colength is `δ` by
`UnitsLieColengthStatement`. -/
theorem glPicardKernel_of (hK : PicardKernelStatement.{u})
    (hO : SpectralOrderStatement.{u}) (hN : SpectralNormalizationStatement.{u})
    (hU : UnitsLieColengthStatement.{u}) : GLPicardKernelStatement.{u} := by
  intro K _ _ P hP hd hs n m b b' _ _ L p hp
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ := hK K (FiniteFreeAlgebraUnits.groupScheme b)
    (FiniteFreeAlgebraUnits.groupScheme b')
    (FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP))
    (isIso_baseChange_unitsMap hO hN P hP hd hs b b') L p hp
  refine ⟨Q, h1, h2, h3, h4, ?_⟩
  rw [h5]
  have hl := ((hU P hP hd hs).2 b b').2
  exact congrArg (fun x : ℕ∞ => (x : WithBot ℕ∞)) hl

end Langlands.Ngo.LinearSpringer
