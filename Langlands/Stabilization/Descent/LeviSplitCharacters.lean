import Langlands.Stabilization.Coefficient.Global
import Mathlib.Algebra.Exact.Basic

/-! # The relative lattice inside split Levi characters -/

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter Representation

/-- Passage from the exact sequence of central characters to the lattice
sequence for the moving determinants in MW VI.6.2. -/
def LeviSplitCharactersStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L R : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {b : W → ComplexGL R.n}
    {D : EndoscopicDatum L a} {E : EndoscopicDatum R b}
    (A : GlobalData F D) (B : GlobalData F E)
    {X I : Type} [AddCommGroup X] [Finite I]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X) (e : Module.Basis I ℤ X)
    (i : X →ₗ[ℤ] B.G.M) (p : B.G.M →ₗ[ℤ] A.G.M),
    Function.Injective i → Function.Exact i p → Function.Surjective p →
    (∀ g x, i (ρ g x) = B.G.ρ g (i x)) → (∀ g y, p (B.G.ρ g y) = A.G.ρ g (p y)) →
    (∀ g j, ∃ k, ρ g (e j) = e k) →
    ∀ θ : Coinvariants ρ ≃ₗ[ℤ] Coinvariants ρ,
    (∀ x y, θ (Coinvariants.mk ρ x) = Coinvariants.mk ρ y →
      B.θ (B.G.splitMap (i x)) = B.G.splitMap (i y)) →
    (∀ z, A.G.splitMap (p (B.pull z)) = A.θ (A.G.splitMap (p z))) →
    Module.Free ℤ (Coinvariants ρ) ∧ Module.Finite ℤ (Coinvariants ρ) ∧
    ∃ q : B.G.splitLattice →ₗ[ℤ] A.G.splitLattice,
      (∀ z, q (B.G.splitMap z) = A.G.splitMap (p z)) ∧ Function.Surjective q ∧
      (∀ y, q (B.θ y) = A.θ (q y)) ∧
      ∃ (u : q.ker ≃ₗ[ℤ] q.ker) (f : Coinvariants ρ →ₗ[ℤ] q.ker),
        (∀ y, (u y).val = B.θ y.val) ∧
        (∀ x, (f (Coinvariants.mk ρ x)).val = B.G.splitMap (i x)) ∧
        Function.Injective f ∧ (∀ y : q.ker, ∃ n : ℕ, 0 < n ∧ n • y ∈ f.range) ∧
        (∀ x, f (θ x) = u (f x)) ∧ Function.Bijective (f.baseChange ℚ) ∧
        quotientDet ℚ θ = quotientDet ℚ u

end Langlands.Stabilization.Descent
