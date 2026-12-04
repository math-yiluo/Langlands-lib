import Langlands.Automorphic.SimpleAlgebraGammaExistsStatement
import Langlands.Automorphic.NonsplitSimpleAlgebraGammaExistsStatement
import Langlands.Automorphic.NonsplitSimpleAlgebraGammaExistsProof
import Langlands.Automorphic.SplitSimpleAlgebraGammaExists

/-! # Gamma factors of the irreducible admissible representations of a central simple algebra

The theorem `simpleAlgebraGammaExists` proves `SimpleAlgebraGammaExistsStatement`: for a finite
extension `F` of `ℚ_p`, a central simple `F`-algebra `B` of dimension `n²`, a nontrivial unitary
additive character `ψ` of `F` and an irreducible admissible representation `π` of `Bˣ`, there are a
nonzero rational function `gam` of `q^(-s)` and an additive Haar measure on `B` such that `gam` is
a Godement–Jacquet gamma factor (`IsSimpleGammaFactor`) for the functions on `B` that vanish off
`Bˣ` and restrict on `Bˣ` to elements of `biSmoothMatrixCoefficients π` (Godement–Jacquet 1972,
Theorem 3.3).

The proof distinguishes whether `B` is isomorphic to `M_n(F)` as an `F`-algebra
(`simpleAlgebraGammaExists_of_nonsplit`). If it is, `splitSimpleAlgebraGammaExists` gives the
conclusion; if it is not, `nonsplitSimpleAlgebraGammaExists` gives it. -/

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

/-- `NonsplitSimpleAlgebraGammaExistsStatement` implies `SimpleAlgebraGammaExistsStatement`. Either
`B` admits an `F`-algebra isomorphism onto `M_n(F)`, and `splitSimpleAlgebraGammaExists` applies,
or it admits none, and the hypothesis applies. -/
theorem simpleAlgebraGammaExists_of_nonsplit (h : NonsplitSimpleAlgebraGammaExistsStatement) :
    SimpleAlgebraGammaExistsStatement := by
  intro p _ F TF n B _ _ _ hc hs hr
  by_cases hiso : Nonempty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier)
  · exact splitSimpleAlgebraGammaExists p F TF n B hc hs hr hiso
  · exact h p F TF n B hc hs hr (not_nonempty_iff.mp hiso)

/-- **Godement–Jacquet (1972), Theorem 3.3: gamma factors.** The proposition
`SimpleAlgebraGammaExistsStatement` holds. -/
theorem simpleAlgebraGammaExists : SimpleAlgebraGammaExistsStatement :=
  simpleAlgebraGammaExists_of_nonsplit nonsplitSimpleAlgebraGammaExists

end Langlands.Automorphic.DivisionHeckeClass
