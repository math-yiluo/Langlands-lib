import Langlands.Correspondence.Laumon.FourierFiniteCycles
import Langlands.Correspondence.Laumon.VanishingCyclesNaturalProperExchange

/-!
# Inputs for the finite Fourier vanishing-cycles comparison

The comparison uses trait restriction, natural proper exchange and support at infinity.
For concentration in degree `−1`, separate the trait calculation for a perverse complex
from the acyclicity of the kernel for the trivial character.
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

local notation "Λ[" ℓ "]" => Profinite.padicAlgClRingObj ℓ

/-- The vanishing-cycle stalk of a curve-perverse complex restricted to a finite-point trait of
the affine line is concentrated in degree `−1`, as in Laumon (2.3.2). -/
def PerverseFiniteTraitVanishingDegreeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (κ : Type u) [Field κ] [Algebra k κ] [Finite κ] (a : κ)
    (F : Dᵇc((fourierLine k).left)⟦Λ[ℓ]⟧),
    (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj F)) →
    ∀ n : ℤ, n ≠ -1 →
      IsZero (pointStalkCohomology Λ[ℓ] (𝟙 (Spec (.of (endRing κ))))
        (vanishingCycles Λ[ℓ] (ι := endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
          (L((finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧).obj F.obj))
        (finiteFourierTargetPoint κ) n)

/-- For the trivial character, the shifted extended Fourier kernel on the finite chart has
zero vanishing cycles on the whole special fibre. The kernel is pulled back from the source
projective line in this case. -/
def TrivialCharacterFiniteChartAcyclicityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (κ : Type u) [Field κ] [Algebra k κ] [Finite κ] (a : κ)
    (K : Dᵇc((fourierLine k).left)⟦Λ[ℓ]⟧),
    IsZero (finiteFourierChartVanishingCycles ℓ (1 : AddChar k (PadicAlgCl ℓ)) a K)

/-- Finite Fourier vanishing cycles from the trait-restriction comparison, the coherent
proper exchange, the acyclicity on the affine source open, the perverse trait calculation
and the acyclicity for the trivial character. -/
def FourierFiniteVanishingCyclesReductionStatement : Prop :=
  ArithmeticFourierTraitRestrictionStatement.{u} →
    VanishingCyclesNaturalProperExchangeStatement.{u} →
    FiniteFourierChartAcyclicityStatement.{u} →
    PerverseFiniteTraitVanishingDegreeStatement.{u} →
    TrivialCharacterFiniteChartAcyclicityStatement.{u} →
    FourierFiniteVanishingCyclesStatement.{u}

end Langlands.Henniart.Laumon
