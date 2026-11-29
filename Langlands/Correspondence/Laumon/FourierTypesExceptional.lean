import Langlands.Correspondence.Laumon.FourierTypes

/-!
# Exceptional irreducible middle extensions map to a sheaf of kernel type

Laumon 1987, (1.4.2), p. 148: an irreducible lisse sheaf `F` on a dense open `U` of the affine line
with a geometric constituent `Lψ(a x)`, `a ∈ k̄`, is the restriction to `U` of the sheaf
`π_*(i'^* Lψ(xx') ⊗ q^* E)` of type `(T2)` attached to the closed point of parameter `a` and a
Weil sheaf `E` on it. This module states the part of this identification that the classification
of `Langlands.Henniart.Laumon.WeilFourierTypeExchangeStatement` uses: the middle extension `j_* F`
admits a nonzero morphism to such a sheaf.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- **An exceptional irreducible lisse sheaf maps to a sheaf of kernel type** (Laumon (1.4.2),
p. 148). For a nontrivial character `ψ` of the finite field `k`, an irreducible lisse Weil sheaf
`F` on a dense open `j : U ↪ 𝔸¹` with a geometric constituent `Lψ(a x)`, `a ∈ k̄`
(weil-conjectures' `WeilSheaf.HasLinearArtinSchreierConstituent`), admits a closed point datum
`P` and a nonzero morphism of Weil sheaves `j_* F ⟶ π_*(i'^* Lψ(xx') ⊗ q^* E)` on the line. -/
def ExceptionalKernelMorphismStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ (D : WeilSheaf.LisseOnDenseOpen k ℓ) (a : AlgebraicClosure k),
      D.sheaf.IsIrreducibleLisse → D.sheaf.HasLinearArtinSchreierConstituent ψ a D.j →
      ∃ (P : FourierPointDatum k ℓ) (f : D.directImage ⟶ P.kernelSheaf ψ), f ≠ 0

end Langlands.Henniart.Laumon
