import Langlands.Shimura.PEL.HarrisKottwitzVirtualCorrection

/-! # The unpolarized virtual bimodule -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

/-- Amplify a self-centralizing field action to an algebra containing that
field with regular generator. Realize the two actions on the away Tate module
by left and right multiplication. -/
def VirtualBimoduleStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M]
    (ρ : M →ₐ[ℚ] End0 X.abelian) (g : M)
    {A : Type} [Ring A] [Nontrivial A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    [Algebra K A] [Algebra K M] (j : M →ₐ[K] A)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) : Prop :=
  Function.Injective ρ → ρ g = X.frobenius →
  (∀ f : End0 X.abelian, f ∈ ρ.range ↔ ∀ a, Commute (ρ a) f) →
  (∀ x : A, Commute x (j g) → ∃ d : ℕ, ∃ c : Fin d → K, x = ∑ i, c i • (j g) ^ (i : ℕ)) →
  ∃ (Y : VirtualTwist v r) (L : A →ₐ[ℚ] End0 Y.abelian) (σ : M →+* End0 Y.abelian),
    (∃ d : ℕ, Y.abelian.HasRelativeDimension d ∧ 2 * d = Module.finrank ℚ A) ∧
    Function.Injective σ ∧ (∀ t, σ (algebraMap K M t) = L (algebraMap K A t)) ∧
    σ g = Y.frobenius ∧ (∀ a t, Commute (σ t) (L a)) ∧
    (∀ f, f ∈ σ.range ↔ Commute Y.frobenius f ∧ ∀ a, Commute (L a) f) ∧
    let T := Over.mk (traitAwayPoint v).hom
    letI := GroupScheme.Tate.primeToFiniteAdeleModule Y.abelian.toGrp T hAway
    let map := fun f : End0 Y.abelian => Tate.rationalHomMap T (fun n => n.Coprime p) f.asHom
    ∃ η : (PrimeToFiniteAdeles p ⊗[ℚ] A) ≃ₗ[PrimeToFiniteAdeles p] Tate.RationalAway Y.abelian T p,
      (∀ a x, map (L a) (η x) = η ((1 ⊗ₜ[ℚ] a) * x)) ∧
      ∀ t x, map (σ t) (η x) = η (x * (1 ⊗ₜ[ℚ] j t))

end Langlands.Shimura.PEL.KottwitzPointCount
