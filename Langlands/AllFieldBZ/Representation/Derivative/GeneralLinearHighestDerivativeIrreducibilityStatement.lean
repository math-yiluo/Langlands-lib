import Langlands.AllFieldBZ.Representation.Derivative.Iteration
import Mathlib.RepresentationTheory.Irreducible

/-!
# Statement: irreducibility of the highest derivative over any nonarchimedean local field

The first assertion of Zelevinsky 1980, Theorem 8.1, for the Library's all-field normalized
Bernstein–Zelevinsky derivative: the highest positive derivative of an irreducible smooth
representation of `GL_N(F)`, `N > 0`, is irreducible. This module states the proposition and
does not prove it. See the paired Markdown.
-/

noncomputable section

namespace Langlands.AllFieldBZ.Derivative

open Langlands.GeneralLinear Langlands.HarmonicAnalysis

universe uF uV

/-- For every nonarchimedean local field `F` with topological data `T`, every `N > 0`, every
nontrivial unitary additive character `ψ` and every irreducible smooth representation `π` of
`GL_N(F)` on a space in `Type (max uF uV)`: if `0 < k ≤ N`, the derivative of order `k` of `π`
is nonzero and every derivative of higher order vanishes, then the derivative of order `k` is
irreducible. -/
def GeneralLinearHighestDerivativeIrreducibility (F : LocalFieldPackage.{uF})
    (T : F.TopologicalData) : Prop :=
  letI := T.topology
  ∀ (N : ℕ), 0 < N →
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
      (π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)),
      Representation.IsIrreducible π.representation →
      ∀ (k : ℕ) (hk : k ≤ N), 0 < k →
        Nontrivial ((generalLinearDerivative T ψ N k hk).obj π) →
        (∀ (j : ℕ) (hj : j ≤ N), k < j →
          Subsingleton ((generalLinearDerivative T ψ N j hj).obj π)) →
        Representation.IsIrreducible ((generalLinearDerivative T ψ N k hk).obj π).representation

end Langlands.AllFieldBZ.Derivative
