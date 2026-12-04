import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.TameCovers

/-!
# Inputs for the support and concentration of the local Fourier transforms

Laumon deduces Proposition (2.4.2.2), printed p. 163, from a global representative of the
input, the comparison Lemme (2.4.2.1), the finite chart calculation (2.3.2.1) and the stationary
phase at infinity (2.3.3.1). The global representative is a perverse complex on `𝔸¹_k` with
lisse cohomology on `𝔾_m` that restricts to the input at the source end of the phase.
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

/-- **Global representatives of the local inputs** (the passage from local to global of Laumon
(2.2.2), printed pp. 156–157, by the canonical extension of Gabber and Katz, Théorème (2.2.2.2)).
For a lisse `ℓ`-adic sheaf `V` on the punctured trait and a phase `φ` there is a bounded
constructible complex `K` on `𝔸¹_k` whose Weil realization is perverse, whose cohomology sheaves
are lisse on `𝔾_m`, and which represents `V` at the source end of `φ` in the perverse
normalization (`LocalFourierRepresentative`). -/
def LocalFourierRepresentativeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (φ : LocalFourierPhase) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)),
    ∃ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
      (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
        WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) ∧
      (∀ n : ℤ, IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
        (curveCohomologySheaf ℓ (fourierLine k).left K n))) ∧
      Nonempty (LocalFourierRepresentative ℓ K V φ)

/-- **Laumon, Proposition (2.4.2.2), reduced to its inputs.** The comparison of the local and
global vanishing cycles, the finite chart calculation, the stationary phase at infinity, the
continuity of the vanishing stalks on charts of finite type and the global representatives imply
`LocalFourierConcentrationStatement`. -/
def LocalFourierConcentrationReductionStatement : Prop :=
  LocalFourierChartComparisonStatement.{u} →
    FourierFiniteVanishingCyclesStatement.{u} →
    FourierInfinityStationaryPhaseStatement.{u} →
    AdicNearbyVanishingStalkStatement.{u} →
    LocalFourierRepresentativeStatement.{u} →
    LocalFourierConcentrationStatement.{u}

end Langlands.Henniart.Laumon
