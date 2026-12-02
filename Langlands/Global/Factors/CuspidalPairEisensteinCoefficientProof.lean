import Langlands.Global.Factors.CuspidalPairEisensteinCoefficientReduction
import Langlands.Global.Factors.CuspidalPairEisensteinUnfoldingProof
import Langlands.Global.Factors.CuspidalPairEisensteinLocalNumeratorProof

/-! # Shahidi's generic coefficient identity for a cuspidal pair

`cuspidalPairEisensteinCoefficient` proves `CuspidalPairEisensteinCoefficientStatement` by
applying `cuspidalPairEisensteinCoefficientReduction` to its two premises:

* the unfolding of the generic coefficient to the open-cell integral,
  `cuspidalPairEisensteinUnfolding`;
* the local numerator of the open-cell integral, `cuspidalPairEisensteinLocalNumerator`.

See the paired Markdown. -/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

/-- **Shahidi's generic coefficient identity for a cuspidal pair** (Shahidi 1981, proof of
Theorem 5.1, pp. 351–352). Take two actual cuspidal realizations with unitary central
characters, spectral presentations of both, a standard additive character and a finite set `S`
of finite places containing both exceptional sets. There is one finite set `S₀ ⊇ S` of finite
places such that at every `s₀` with `Re s₀ = 0` there are a section `φ`, a function `c`,
meromorphic on `ℂ` and analytic and nonzero at `s₀`, and a real `σ` with the following property.
For `Re s > σ` the family `‖L_v(1 + s, π_v × π'_v) - 1‖` over the finite places `v ∉ S₀` is
summable, the product of the local factors has a value `Λ`, and `c s = Λ · coeff ψ φ s`. -/
theorem cuspidalPairEisensteinCoefficient :
    CuspidalPairEisensteinCoefficientStatement.{u, uQ} :=
  cuspidalPairEisensteinCoefficientReduction.{u, uQ}
    cuspidalPairEisensteinUnfolding.{u}
    cuspidalPairEisensteinLocalNumerator.{u, uQ}

end Langlands.Global
