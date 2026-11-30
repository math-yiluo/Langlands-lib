import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetLocalReduction
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanLocalJacquetRealProof
import Langlands.Global.RankinSelberg.ComplexTwoBlockJacquetProof

/-! # The archimedean Jacquet integral for a pair of cuspidal Whittaker spaces

`cuspidalPairEisensteinArchimedeanJacquet` proves `CuspidalPairEisensteinArchimedeanJacquetStatement`
by applying the reduction `cuspidalPairEisensteinArchimedeanJacquetLocalReduction` to the local
real and complex two-block theorems `archimedeanTwoBlockJacquetReal` and
`archimedeanTwoBlockJacquetComplex`. See the paired Markdown. -/

set_option autoImplicit false

universe u

namespace Langlands.Global

/-- **The archimedean Jacquet integral for a pair of cuspidal Whittaker spaces.** For two actual
cuspidal realizations with unitary central characters and nonzero Whittaker spaces, and every
`s₀` with `Re s₀ = 0`, some smooth compact-finite induced section has an archimedean Jacquet
integral that converges absolutely on a right half-plane and agrees there with a meromorphic
function analytic and nonzero at `s₀`. -/
theorem cuspidalPairEisensteinArchimedeanJacquet :
    CuspidalPairEisensteinArchimedeanJacquetStatement.{u} :=
  cuspidalPairEisensteinArchimedeanJacquetLocalReduction.{u}
    ⟨archimedeanTwoBlockJacquetReal, archimedeanTwoBlockJacquetComplex⟩

end Langlands.Global
