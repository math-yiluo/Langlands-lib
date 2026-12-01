import Langlands.HarmonicAnalysis.UnitConjugation.InvariantDistribution
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet
import Langlands.LocalField.ResidueNormalization
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Harish-Chandra's Theorem 4.4: local boundedness on the Lie algebra of `Aˣ`

Clauses (1) and (3) of Harish-Chandra's Theorem 4.4 (Theorem 3 of the original) for the Lie
algebra `A` of the unit group `Aˣ` of a finite-dimensional semisimple algebra over a
nonarchimedean local field `F` of characteristic zero: the Fourier transform of a
conjugation-invariant distribution supported in the closure of the saturation of a compact set
is given by a locally integrable function `Θ`, and `|η|^{1/2} Θ` is bounded on every compact set,
where `η = adjointEta F` is Harish-Chandra's discriminant on the Lie algebra and `|·|` is the
normalized absolute value of `F` (`LieAlgebraFourierBoundStatement`). The statement is not
proved here.

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (notes by
DeBacker and Sally, 1999), Introduction, printed pp. 1–2, Theorem 4.4, printed p. 31,
Remark 4.5, printed p. 32, and Corollary 6.2, printed p. 38.
-/

namespace Langlands.HarmonicAnalysis

open MeasureTheory UnitConjugation

/-- **Harish-Chandra's Theorem 4.4, clauses (1) and (3)**, for the unit group of a
finite-dimensional semisimple algebra. For every nonarchimedean local field `F` of
characteristic zero, every finite-dimensional semisimple `F`-algebra `A` with its module
topology and Borel σ-algebra, every nontrivial continuous unitary character `ψ` of `F`, every
symmetric nondegenerate bilinear form `B` on `A` invariant under conjugation by `Aˣ`, every
additive Haar measure `μ` on `A`, every compact `ω ⊆ A` and every conjugation-invariant
distribution `T` on `A` supported in the closure of `⋃_u u ω u⁻¹`, there is a function
`Θ : A → ℂ`, locally integrable for `μ`, with `T̂(f) = ∫ Θ(X) f(X) dμ(X)` for every
Schwartz–Bruhat function `f`, where `T̂(f) = T(f̂)` and `f̂(Y) = ∫ ψ(B(Y, X)) f(X) dμ(X)`, and
such that for every compact `K ⊆ A` there is a constant `C` with `‖Θ(X)‖ |η(X)|^{1/2} ≤ C` for
all `X ∈ K`. Here `η(X)` is the coefficient of `t^ℓ` in `det(t - ad X)`, `ℓ` the rank, and `|·|`
is the normalized absolute value of `F`, under which a uniformizer has absolute value `q⁻¹`. -/
def LieAlgebraFourierBoundStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (ω : Set A), IsCompact ω →
      ∀ T ∈ invariantSupportedIn ω,
        ∃ Θ : A → ℂ, LocallyIntegrable Θ μ.measure ∧
          (∀ f : SchwartzBruhat A,
            distributionFourier ψ hB.isSymm hB.nondegenerate μ T f =
              ∫ X, Θ X * f X ∂μ.measure) ∧
          ∀ K : Set A, IsCompact K → ∃ C : ℝ, ∀ X ∈ K,
            ‖Θ X‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F X)) ≤ C

end Langlands.HarmonicAnalysis
