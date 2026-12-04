import Langlands.Correspondence.Laumon.LocalFourierNearby

/-!
# The tame character formulas on nearby stalks

The six computations of Laumon (2.5.3.1), stated on the degree-one nearby stalks of the
local Fourier kernels with their canonical arithmetic actions, and the statement that they
imply the published formulas for every compatible local Fourier system.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- The six tame character computations as statements about the canonical nearby stalks. -/
def LocalFourierTameNearbyCharacterStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    let C₁ := localFourierInput (k := k) ℓ (ProEtale.LisseSheaf.unit ℓ)
    (IsEquivariantlyIsomorphic
        (localFourierNearbyStalkAction ℓ ψ .zeroInfinity C₁)
        (endGenericStalkAction k ℓ .dualInfinity
          (lisseComplex ℓ (puncturedEnd k .dualInfinity) (ProEtale.LisseSheaf.unit ℓ)).obj) ∧
      IsEquivariantlyIsomorphic
        (localFourierNearbyStalkAction ℓ ψ .infinityZero C₁)
        (endGenericStalkAction k ℓ .dualZero
          (ProEtale.tateTwistDerived (puncturedEnd k .dualZero) ℓ (-1))) ∧
      IsZero (localFourierNearbyStalk ℓ ψ .infinityInfinity C₁)) ∧
    ∀ (n : ℕ) [NeZero n] (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
      (χ : AddChar (ZMod n) (PadicAlgCl ℓ)), χ ≠ 1 →
      let C₀ := localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .zero χ)
      let Cinf := localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .infinity χ)
      IsEquivariantlyIsomorphic
          (localFourierNearbyStalkAction ℓ ψ .zeroInfinity C₀)
          (endGenericStalkAction k ℓ .dualInfinity
            (endKummerGaussComplex k ℓ n hζ₀ .dualInfinity χ χ ψ)) ∧
        IsEquivariantlyIsomorphic
          (localFourierNearbyStalkAction ℓ ψ .infinityZero Cinf)
          (endGenericStalkAction k ℓ .dualZero
            (endKummerGaussComplex k ℓ n hζ₀ .dualZero χ χ⁻¹ ψ)) ∧
        IsZero (localFourierNearbyStalk ℓ ψ .infinityInfinity Cinf)

/-- The nearby character computations imply Laumon (2.5.3.1) for every
compatible local Fourier system. -/
def LocalFourierTameNearbyReductionStatement : Prop :=
  LocalFourierTameNearbyCharacterStatement.{u} → LocalFourierTameCharacterStatement.{u}

end Langlands.Henniart.Laumon
