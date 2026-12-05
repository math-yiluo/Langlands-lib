import Langlands.HarmonicAnalysis.UnitConjugation.FourierRegularityStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Algebra.Constructions

/-!
# Harish-Chandra's Theorem 4.4 for distributions invariant under a large subgroup of units

The local summability clause of Harish-Chandra's Theorem 4.4 (Theorem 3 of the original), for a
finite-dimensional semisimple algebra `A` over a nonarchimedean local field `F` of
characteristic zero and distributions on `A` invariant under conjugation by an open subgroup
`Γ` of finite index in `Aˣ` that contains the commutator subgroup of `Aˣ`: the Fourier transform
of such a distribution, supported in the closure of the `Aˣ`-saturation of a compact set, is
given by a locally integrable function (`LieAlgebraSubgroupFourierRegularityStatement`). This is
Harish-Chandra's theorem for the connected reductive group `SL₁(A) × Z(A)ˣ`, whose Lie algebra
is identified with `A` in characteristic zero; see the paired Markdown. The statement is not proved here.

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (notes by
DeBacker and Sally, 1999), Introduction, printed pp. 1–2, and Theorem 4.4, printed p. 31,
clause (1) with the local summability of `F`.
-/

namespace Langlands.HarmonicAnalysis

open MeasureTheory UnitConjugation

/-- **Harish-Chandra's Theorem 4.4, local summability clause, for a subgroup of units
containing the commutators.** For every nonarchimedean local field `F` of characteristic zero,
every finite-dimensional semisimple `F`-algebra `A` with its module topology and Borel
σ-algebra, every open subgroup `Γ` of finite index in `Aˣ` containing the commutator subgroup
of `Aˣ`, every nontrivial continuous unitary character `ψ` of `F`, every symmetric
nondegenerate bilinear form `B` on `A` invariant under conjugation by `Aˣ`, every additive Haar
measure `μ` on `A`, every compact `ω ⊆ A` and every distribution `T` on `A` invariant under
conjugation by `Γ` and supported in the closure of `⋃_{u ∈ Aˣ} u ω u⁻¹`, there is a function
`Θ : A → ℂ`, locally integrable for `μ`, with `T̂(f) = ∫ Θ(X) f(X) dμ(X)` for every
Schwartz–Bruhat function `f`, where `T̂(f) = T(f̂)` and `f̂(Y) = ∫ ψ(B(Y, X)) f(X) dμ(X)`. -/
def LieAlgebraSubgroupFourierRegularityStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (ω : Set A), IsCompact ω →
      ∀ T ∈ subgroupInvariantSupportedIn Γ ω,
        ∃ Θ : A → ℂ, LocallyIntegrable Θ μ.measure ∧
          ∀ f : SchwartzBruhat A,
            distributionFourier ψ hB.isSymm hB.nondegenerate μ T f =
              ∫ X, Θ X * f X ∂μ.measure

/-- The case `Γ = Aˣ` is `LieAlgebraFourierRegularityStatement`. -/
theorem LieAlgebraSubgroupFourierRegularityStatement.lieAlgebraFourierRegularity.{u, v}
    (h : LieAlgebraSubgroupFourierRegularityStatement.{u, v}) :
    LieAlgebraFourierRegularityStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ ψ B hB μ ω hω T hT
  let := IsModuleTopology.isTopologicalRing F A
  exact h F A ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) inferInstance le_top ψ B hB μ ω hω T
    (invariantSupportedIn_le_subgroupInvariantSupportedIn ⊤ ω hT)

end Langlands.HarmonicAnalysis
