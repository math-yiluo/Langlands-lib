import Langlands.Representation.CuspidalSupport.BernsteinBlockTensorQuasiInverseReduction
import Langlands.Representation.CuspidalSupport.BernsteinInducedProgeneratorProof

/-! # Renard VI.10.2, Theorem: the tensor quasi-inverse of the Bernstein block equivalence

For the induced progenerator `Π_Ω` of a Bernstein block and every object `τ` of the block, the
evaluation `Hom_G(Π_Ω, τ) ⊗_{R_Ω} Π_Ω → τ` is bijective: the `ℤ`-linear evaluation
`α ⊗ w ↦ α(w)` on `Hom_G(Π_Ω, τ) ⊗[ℤ] Π_Ω` is onto, with kernel the span of the balancing
differences. The proof applies the published reduction from the VI.10.1 progenerator theorem.
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.10.2, Theorem: `M ↦ M ⊗_{R_Ω} Π_Ω` is quasi-inverse to `Hom_G(Π_Ω, ·)` on the
Bernstein block, in the form of `BernsteinBlockTensorQuasiInverseStatement`. -/
theorem bernsteinBlockTensorQuasiInverse : BernsteinBlockTensorQuasiInverseStatement.{uF, uV} :=
  bernsteinBlockTensorQuasiInverse_of_inducedProgenerator bernsteinInducedProgeneratorTheorem

end Langlands.CuspidalSupport
