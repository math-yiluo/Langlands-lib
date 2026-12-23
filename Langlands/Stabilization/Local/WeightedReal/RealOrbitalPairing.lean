import Langlands.Stabilization.Local.WeightedReal.ElementLaws
import Langlands.Stabilization.Local.WeightedReal.OrbitalPairing

/-! # The pairing of real weighted orbital integrals on `D_orb ⊗ Mes(M(ℝ))*`

The real weighted orbital integrals `weightedJ` of a Levi space `M̃` of `G̃`
over `ℝ` define a pairing between `D_orb(M̃(ℝ), ω) ⊗ Mes(M(ℝ))*` and
`C_c^∞(G̃(ℝ)) ⊗ Mes(G(ℝ))`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology Langlands.HarmonicAnalysis
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ}

/-- Real points of an affine group scheme of finite type over `ℝ` form a
locally compact group. -/
local instance realPointsLocallyCompact (H : GroupScheme (Spec (CommRingCat.of ℝ)))
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] :
    LocallyCompactSpace (rationalPoints H) :=
  rationalPoint_locallyCompactSpace ℝ H

namespace RealJData

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- The neutral centralizer of a point lies in its full twisted centralizer. -/
theorem neutral_le (X : RealJData D R a) (p : rationalPoints M) :
    X.neutral p ≤ (rationalTwist τ).centralizer p :=
  (schemeCentralizer M τ p (X.C p).Z (X.C p).i (X.C p).represents).2.1

end RealJData

/-- The character `ω` of `G(ℝ)` restricted to `M(ℝ)` along the Levi embedding. -/
def leviCharacter (D : LeviChart θ τ) (w : rationalPoints G →* ℂˣ) :
    rationalPoints M →* ℂˣ :=
  w.comp (rationalPoints.map D.j)

/-- The pairing of MW V.1.3 for real weighted orbital integrals.

The orbital side is the real twisted space `M̃(ℝ)` (the twist `τ` acting
on `M(ℝ)`), with the neutral centralizers `X.neutral p`, the smooth
compactly supported tests on the manifold `M(ℝ)` and the character
`ω_M = ω ∘ j`. Its orbital forms span `D_orb(M̃(ℝ), ω)`; `hint` is the
absolute convergence of all orbital integrals of tests.

Assume: `ω` is continuous; twisted conjugacy classes in `M(ℝ)` are locally
closed; conjugation by `y` carries the neutral centralizer of `p` onto that
of `y⁻¹ p τ(y)`; the neutral centralizer has finite index in the full
centralizer; `weightedJ` satisfies the four laws `ElementLaws`: it is
linear in the test, it scales by `c(dg', dg) / c(dh', dh)` under change of
the Haar measures of `G(ℝ)` and of the neutral centralizer, it changes by
`ω_M(y)⁻¹` under conjugation by `y` with the transported measure, and it
vanishes when `ω_M` is nontrivial on the full centralizer.

Then there is exactly one linear map from `D_orb ⊗ Mes(M(ℝ))*` to the
linear forms on `C_c^∞(G(ℝ)) ⊗ Mes(G(ℝ))` whose value at
`O_t ⊗ dm*` and `f ⊗ dg` is `weightedJ X ω p dg dh f`, for `t` the orbital
datum with point `p`, Haar measure `dm` on `M(ℝ)` and centralizer measure
`dh`. -/
def RealOrbitalPairingStatement [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) [MeasurableSpace E]
    [BorelSpace E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [ChartedSpace W (rationalPoints M)]
    [IsManifold 𝓘(ℝ, W) ((⊤ : ℕ∞) : WithTop ℕ∞) (rationalPoints M)]
    (w : rationalPoints G →* ℂˣ)
    (hint : ∀ (t : OrbitalDatum X.neutral) (f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)),
      Integrable (weightedOrbit (rationalTwist τ) t.point (X.neutral_le t.point)
        (leviCharacter D w) f) t.orbit.ν) : Prop :=
  let O := orbitalForm (rationalTwist τ) X.neutral X.neutral_le (leviCharacter D w)
    (manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype hint
  Continuous (fun x => (w x : ℂ)) →
    (∀ p : rationalPoints M, IsLocallyClosed {q | (rationalTwist τ).IsConjugate ⊤ p q}) →
    (∀ (p y : rationalPoints M), ∃ e : X.neutral p ≃ₜ* X.neutral ((rationalTwist τ).conj y p),
      ∀ c : X.neutral p, (e c : rationalPoints M) = y⁻¹ * c * y) →
    (∀ p : rationalPoints M,
      ((X.neutral p).subgroupOf ((rationalTwist τ).centralizer p)).FiniteIndex) →
    ElementLaws V X w →
    ∃! Φ : orbitalSpan O ⊗[ℂ] HaarLine.Dual (rationalPoints M) →ₗ[ℂ]
        (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) ⊗[ℂ]
          HaarLine.Mes (rationalPoints G) →ₗ[ℂ] ℂ),
      ∀ (t : OrbitalDatum X.neutral) (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
        (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
        Φ (⟨O t, mem_orbitalSpan O t⟩ ⊗ₜ HaarLine.dualVec _ t.dg) (f ⊗ₜ HaarLine.vec _ dg) =
          weightedJ (V := V) X w t.point dg t.orbit.dh f

end Langlands.Stabilization.Local.WeightedReal
