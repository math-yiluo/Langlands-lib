import Langlands.Stabilization.Coefficient.Comparison

/-! # Levi descent of the global coefficient -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter

universe u

/-- Restriction on the character modules of dual centres, from the Levi to the group.
The kernel has a basis permuted by Galois, given geometrically by the omitted simple roots. -/
def LeviCentreRestriction {F X M : Type} [Field F] [AddCommGroup X] [AddCommGroup M]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X)
    (σ : Representation ℤ Gal(AlgebraicClosure F/F) M) : Prop :=
  ∃ p : X →ₗ[ℤ] M, (∀ g x, p (ρ g x) = σ g (p x)) ∧ Function.Surjective p ∧
    ∃ (ι : Type) (_ : Finite ι) (b : Module.Basis ι ℤ (LinearMap.ker p)),
      ∀ g i, ∃ j, ρ g (b i) = (b j : X)

/-- The coefficient proposition of Mœglin–Waldspurger VI.6.2, with the two
cohomological cancellations and positivity of both Levi factors. -/
def CoefficientLeviDescentStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L R : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {b : W → ComplexGL R.n}
    {D : EndoscopicDatum L a} {E : EndoscopicDatum R b}
    (A : GlobalData F D) (B : GlobalData F E),
    L.toMatrixLGroup.IsReductiveModel → HasDiagonalCartan D.dual →
    R.toMatrixLGroup.IsReductiveModel → HasDiagonalCartan E.dual →
    LeviCentreRestriction B.G.ρ A.G.ρ → LeviCentreRestriction B.H.ρ A.H.ρ →
    A.G.kernelOrder = B.G.kernelOrder ∧ A.H.kernelOrder = B.H.kernelOrder ∧ k A = k B ∧
    0 < iLevi D E ∧ 0 < iPrimeLevi A B ∧
    mwCoefficient A * (iPrimeLevi A B)⁻¹ * (mwCoefficient B)⁻¹ =
      (barredAutOrder D : ℚ)⁻¹ * barredAutOrder E

end Langlands.Stabilization.Coefficient
