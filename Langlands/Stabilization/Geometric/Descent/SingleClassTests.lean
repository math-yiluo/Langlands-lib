import Langlands.Stabilization.Geometric.Descent.RawIsolation
import Langlands.Stabilization.Geometric.Descent.RawCovariance
import Langlands.Stabilization.Geometric.Descent.IsolatedProjection

/-! # Evaluation at a single contributing rational class -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

attribute [local instance] GeometricTests.partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_locallyCompact
  GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {K : ∀ i, Levels (G.component i).G}

namespace RawInvariant

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {C : CoefficientFamilies.{u,v,w,r} A} {f : RawInvariant χ S} {x : RationalOrbit χ S}

/-- The test expansion with the measure laws restricted to the class of `x`. -/
structure TestAt (f : RawInvariant χ S) (C : CoefficientFamilies.{u,v,w,r} A)
    (K : ∀ i, Levels (G.component i).G) (x : RationalOrbit χ S) : Prop where
  expansion : f.TestExpansion C K
  support : C.FormSupport elliptic
  variation : A.LocalVariation elliptic
  covariance : f.CovariantAt (q := q) x K
  scales : ∀ y : RationalOrbit χ S, y.pair.Meets S (K y.i) →
    SameRationalClass q S K ⟨x.i, x.s, x.pair⟩ ⟨y.i, y.s, y.pair⟩ → f.ScalesAt y

theorem TestAt.single (h : f.TestAt C K x) (ha : A.admissibleΓ (A.orbital x.orbitalClass))
    (hx : x.pair.Meets S (K x.i))
    (hw : invariantWeight (G.component x.i).reductive S (K x.i) x.s ≠ 0)
    (hs : ∀ y : InvariantRow A, f.Contributes K y → y.label = A.orbital x.orbitalClass →
      SameRationalClass q S K ⟨x.i, x.s, x.pair⟩ y.key)
    {m : OrbitalLift.QuotientMeasure x.heightPoint} {r : ℂˣ} (hr : x.HasOrbitalRatio A m r) :
    C.aEll (A.orbital x.orbitalClass) =
      (Nat.card (x.pair.unitStabilizer S q.kernel (K x.i)) : ℂ)⁻¹ * f x m * (r : ℂ) := by
  let z : InvariantRow A := ⟨x, m, r, hr, f x m⟩
  obtain ⟨s, hrow, hu, hc, he⟩ := h.expansion.atLabel h.variation ha h.support
  change C.aEll _ = z.mass K
  rw [he]
  have same (y) (hy : y ∈ s) : SameRationalClass q S K z.key y.key :=
    hs y (hrow y hy).1 (hrow y hy).2
  by_cases hn : s.Nonempty
  · obtain ⟨y, hy⟩ := hn
    have hsingle : s = {y} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hy, fun t ht => hu t ht y hy ?_⟩
      exact ((same t ht).symm rationalComponentRatio).trans (same y hy) rationalComponentRatio
    rw [hsingle, Finset.sum_singleton]
    have hm := (hrow y hy).1.2.1
    symm
    apply (InvariantRow.mass_eq_iff_of_same (same y hy)).mpr
    rw [show y.raw = f y.rep y.measure from (hrow y hy).1.1]
    exact h.covariance.product (h.scales y.rep hm (same y hy)) hm (same y hy) hr y.realizes
  · have hz : z.raw = 0 := by
      by_contra hne
      obtain ⟨y, hy, _⟩ := hc z ⟨rfl, hx, hw, hne, ha⟩ rfl
      exact hn ⟨y, hy⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty,
      InvariantRow.mass, hz, mul_zero, zero_mul]

end RawInvariant

namespace TrivialQuotient

variable {χ : (globalExtension G).globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {C : CoefficientFamilies.{u,v,w,r} A} {f : RawInvariant χ S} {x : RationalOrbit χ S}

theorem Isolated.test_coefficient (I : Isolated K x) (h : f.TestAt C K x)
    (ha : A.admissibleΓ (A.orbital x.orbitalClass))
    (hw : invariantWeight (G.component x.i).reductive S (K x.i) x.s ≠ 0)
    {m : OrbitalLift.QuotientMeasure x.heightPoint} {r : ℂˣ} (hr : x.HasOrbitalRatio A m r) :
    C.aEll (A.orbital x.orbitalClass) = f x m * (r : ℂ) := by
  rw [h.single ha I.meets hw _ hr, unitStabilizer_card, Nat.cast_one, inv_one, one_mul]
  intro y hy he
  exact (I.same_of_weight y.rep (A.orbital.injective he) hy.2.2.1).symm rationalComponentRatio

end TrivialQuotient
end Langlands.Stabilization.Geometric.Descent
