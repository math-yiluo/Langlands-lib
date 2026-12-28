import Langlands.Stabilization.Geometric.UnipotentParabolicMeasure

/-! # Inducing invariant linear forms by integration along the radical -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Aubert.General
open scoped NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Stabilization.Geometric

attribute [local instance] ParabolicFactors.compactM ParabolicFactors.compactU

/-- The normalized radical integral before averaging over the compact factor. -/
def ParabolicFactors.normalizedSlice {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] (T : ParabolicFactors G) (f : G → ℂ)
    (a : G) (m : T.M) : ℂ :=
  let δ := HaarModulus.restrictCharacter T.U T.M T.decomp.levi_le_normalizer
  ((NNReal.sqrt (δ m : ℝ≥0) : ℝ) : ℂ) *
    ∫ u : T.U, f (a⁻¹ * (m.val * u.val) * a) ∂T.du

/-- The transformation law of the normalized radical integral, and right
translation invariance of its compact average after pairing with an
invariant linear form. The source may be a smaller height group. -/
def ParabolicDistributionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (T : ParabolicFactors G) (f : G → ℂ),
    letI := T.closed.locallyCompactSpace
    (∀ (p : T.P) (a : G) (m : T.M), T.normalizedSlice f (p.val * a) m =
      ((modularCharacter p : ℝ) : ℂ) * T.normalizedSlice f a
        ((T.decomp.projection p)⁻¹ * m * T.decomp.projection p)) ∧
    ∀ {L : Type v} [Group L] (ι : L →* T.M),
      (∀ q : T.M, ∃ y : L, ∀ x : L, ι (y⁻¹ * x * y) = q⁻¹ * ι x * q) →
      ∀ (S : Submodule ℂ (L → ℂ)) (d : S →ₗ[ℂ] ℂ),
        (∀ (y : L) (h h' : S), (∀ x, h'.val x = h.val (y⁻¹ * x * y)) → d h' = d h) →
        ∀ s : G → S, (∀ a x, (s a).val x = T.normalizedSlice f a (ι x)) →
          Continuous (fun k : T.K => d (s k.val)) →
          Continuous (fun a => d (s a)) ∧
          (∀ (p : T.P) (a : G), d (s (p.val * a)) = ((modularCharacter p : ℝ) : ℂ) * d (s a)) ∧
          ∀ g : G, (∫ k : T.K, d (s (k.val * g)) ∂T.dk) = ∫ k : T.K, d (s k.val) ∂T.dk

end Langlands.Stabilization.Geometric
