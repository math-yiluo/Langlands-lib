import Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing
import Langlands.Stabilization.Local.WeightedReal.OrbitalCutoff
import Langlands.Stabilization.Local.WeightedReal.OrbitalHeight
import Langlands.Stabilization.Local.WeightedReal.PerturbationContinuity

/-! # The real pairing on almost compact tests

The pairing of the real weighted orbital integrals between
`D_orb(M̃(ℝ), ω) ⊗ Mes(M(ℝ))*` and `C_c^∞(G̃(ℝ)) ⊗ Mes(G(ℝ))` extends to the
almost compactly supported tests of MW V.1.2, continuously in the test and
independently of the height cutoff near the projected support. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology Langlands.HarmonicAnalysis
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
attribute [local instance] realPointsLocallyCompact

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ}

/-- The pairing of MW V.1.3 on almost compact tests (MW V.1.2).

The data are those of `RealOrbitalPairingStatement`: the orbital forms `O_t`
of the real twisted space `M̃(ℝ)` with the character `ω_M = ω ∘ j` span
`D_orb(M̃(ℝ), ω)`, and `hint` is the absolute convergence of their orbital
integrals. The height `H = realHeight χ v : G(ℝ) → ℝⁿ` is given by
logarithms of absolute values of `θ`-invariant rational characters `χ`,
shifted by `v`; it is assumed smooth (`hH`). Its pull-back
`K(y) = H(D.point y)` to `M(ℝ)` measures the projected support of an
element of `D_orb`.

Assume the hypotheses of `RealOrbitalPairingStatement` (`ω` continuous,
locally closed twisted classes in `M(ℝ)`, equivariant neutral centralizers
of finite index, the laws `ElementLaws`), the convergence of the modified
perturbation sums `ModifiedConvergence`, the height laws
`OrbitalHeightStatement`, the continuity `PerturbationContinuityStatement`,
and that `K` is smooth. Then:

1. every element `δ` of `D_orb(M̃(ℝ), ω)` has finite projected support
   `K(supp δ)`;
2. there is exactly one linear map `Ψ` from `D_orb ⊗ Mes(M(ℝ))*` to the
   linear forms on `C_ac^∞(G(ℝ)) ⊗ Mes(G(ℝ))` (almost compact tests for
   `H`) such that `f ↦ Ψ(δ ⊗ μ)(f ⊗ ν)` is continuous for the almost compact
   topology, `Ψ(O_t ⊗ dm*)(f ⊗ dg) = J(t, dg, dh, f)` (the value
   `weightedJ`) on compactly supported tests `f`, and
   `Ψ(δ ⊗ μ)(f ⊗ ν) = Ψ(δ ⊗ μ)((b ∘ H) f ⊗ ν)` for every cutoff `b` on `ℝⁿ`
   equal to `1` near the projected support of `δ`. -/
def RealCutoffPairingStatement [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) [MeasurableSpace E]
    [BorelSpace E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsManifold 𝓘(ℝ, V) ∞ (rationalPoints G)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [ChartedSpace W (rationalPoints M)]
    [IsManifold 𝓘(ℝ, W) ∞ (rationalPoints M)]
    (w : rationalPoints G →* ℂˣ)
    (hint : ∀ (t : OrbitalDatum X.neutral) (f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)),
      Integrable (weightedOrbit (rationalTwist τ) t.point (X.neutral_le t.point)
        (leviCharacter D w) f) t.orbit.ν)
    {n : ℕ} (χ : Fin n → {c : rationalCharacters G // characterRestrict θ.hom c = c})
    (v : Fin n → ℝ) (hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (realHeight χ v)) : Prop :=
  letI := rationalPoint_t2Space ℝ G
  letI := testTopology V (rationalPoints G)
  letI := almostCompactTopology V (Fin n → ℝ) (realHeight χ v)
  let O := orbitalForm (rationalTwist τ) X.neutral X.neutral_le (leviCharacter D w)
    (manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype hint
  let K : rationalPoints M → Fin n → ℝ := fun y => realHeight χ v (D.point y)
  Continuous (fun x => (w x : ℂ)) →
    (∀ p : rationalPoints M, IsLocallyClosed {q | (rationalTwist τ).IsConjugate ⊤ p q}) →
    (∀ (p y : rationalPoints M), ∃ e : X.neutral p ≃ₜ* X.neutral ((rationalTwist τ).conj y p),
      ∀ c : X.neutral p, (e c : rationalPoints M) = y⁻¹ * c * y) →
    (∀ p : rationalPoints M,
      ((X.neutral p).subgroupOf ((rationalTwist τ).centralizer p)).FiniteIndex) →
    ElementLaws V X w → ModifiedConvergence V X w →
    OrbitalHeightStatement V X w χ v → PerturbationContinuityStatement V X w →
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Fin n → ℝ) ∞ K →
    (∀ δ : orbitalSpan O, (K '' orbitalTestSupport δ.val).Finite) ∧
    ∃! Ψ : orbitalSpan O ⊗[ℂ] HaarLine.Dual (rationalPoints M) →ₗ[ℂ]
        (almostCompact V (Fin n → ℝ) (realHeight χ v) ⊗[ℂ]
          HaarLine.Mes (rationalPoints G) →ₗ[ℂ] ℂ),
      (∀ (δ : orbitalSpan O) (dl : HaarLine.Dual (rationalPoints M))
          (ms : HaarLine.Mes (rationalPoints G)),
        Continuous (fun f => Ψ (δ ⊗ₜ dl) (f ⊗ₜ ms))) ∧
      (∀ (t : OrbitalDatum X.neutral) (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
        (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
        Ψ (⟨O t, mem_orbitalSpan O t⟩ ⊗ₜ HaarLine.dualVec _ t.dg)
            (includeCompactTest V (Fin n → ℝ) hH f ⊗ₜ HaarLine.vec _ dg) =
          weightedJ X w t.point dg t.orbit.dh f) ∧
      ∀ (δ : orbitalSpan O) (dl : HaarLine.Dual (rationalPoints M))
        (ms : HaarLine.Mes (rationalPoints G))
        (b : ManifoldTestFunction 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)),
        (∀ z ∈ K '' orbitalTestSupport δ.val, ∀ᶠ y in 𝓝 z, b.val y = 1) →
        ∀ f, Ψ (δ ⊗ₜ dl) (f ⊗ₜ ms) =
          Ψ (δ ⊗ₜ dl) (includeCompactTest V (Fin n → ℝ) hH
            (cutoffFamily V (Fin n → ℝ) (realHeight χ v) f b) ⊗ₜ ms)

end Langlands.Stabilization.Local.WeightedReal
