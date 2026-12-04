import Langlands.Correspondence.Laumon.LocalFourierBaseChange
import Langlands.Correspondence.Laumon.LocalFourierInverse

/-!
# The local Fourier transforms commute with unramified twists

Statement of the compatibility of the local Fourier transforms with twisting by unramified
`ℓ`-adic characters. Laumon 1987 defines the three local transforms (Définition (2.4.2.3),
p. 163) for a fixed nontrivial additive character `ψ` ((0.2), p. 134), and Henniart 1988, §4.3,
printed p. 510, states that `F^(0,∞')` commutes with unramified twists, from the geometric
origin of the transform. The declaration below is a derived formulation on the Library's raw
local Fourier stalks: it is asserted for every additive character `ψ`, trivial or not, for each
of the three phases and for the arithmetic actions of an arbitrary compatible system of maps
on the vanishing cycles. For an arithmetic lisse sheaf `V` on the punctured origin trait and
the pullback `L` of the unramified line of `χ` from `Spec k`, the degree-one local Fourier
stalk of the input `V ⊗ L` is isomorphic to that of `V`, by an isomorphism that multiplies the
arithmetic action of every `σ'` in the absolute Galois group of `k((t))` by `χ(σ')`. The
Markdown page gives the mathematical reason for the broader scope.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

/-- **The local Fourier transforms commute with unramified twists** (derived formulation of
Henniart 1988, §4.3, p. 510, for `F^(0,∞')` and nontrivial `ψ`; Laumon (2.4.2.3), p. 163). For
every additive character `ψ`, every local Fourier phase `φ`, every compatible system `S`, every
unramified `ℓ`-adic character `χ` of `k((t))` and every arithmetic lisse sheaf `V` at the
origin, let `L` be the unramified line of `χ` pulled back from `Spec k` to the punctured origin
trait. There is an isomorphism from the degree-one local Fourier stalk of `V ⊗ L` to that of
`V` which, for every `σ'` in the absolute Galois group of `k((t))`, carries the action of the
restriction of `σ'` to the henselian end on the first stalk to `χ(σ')` times its action on the
second. The cited sources state the case `φ = .zeroInfinity` with `ψ` nontrivial; the other
cases are an extension of the same argument (see the Markdown page). -/
def LocalFourierUnramifiedTwistStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase) (S : LocalFourierSystem k)
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ)
    (V : LocalFourierEndLisse k ℓ .zero),
    let L := (unramifiedLine k ℓ χ).upperStar ℓ (puncturedEndToBase k .zero)
    let W := fieldLisseTensor ℓ V L
    ∃ τ : localFourierStalk ℓ ψ φ (localFourierInput ℓ W) ≅
        localFourierStalk ℓ ψ φ (localFourierInput ℓ V),
      ∀ σ' : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k),
        IsTwistedIntertwining
          (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ W) (completionRestriction k σ'))
          (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V) (completionRestriction k σ'))
          τ.hom (Profinite.PadicAlgCl.constRingHom ℓ (χ.1 σ' : PadicAlgCl ℓ))

end Langlands.Henniart.Laumon
