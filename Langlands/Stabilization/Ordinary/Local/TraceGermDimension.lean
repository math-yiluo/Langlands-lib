import Langlands.Stabilization.Ordinary.Local.TraceFiberRestriction
import Langlands.Stabilization.Ordinary.Local.FiniteOrbitImage

/-! # Counting orbits to bound the dimension of the local trace germ quotient -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- For a compact set of trace parameters whose full preimage in each component
is covered by finitely many conjugacy classes modulo the central image, the local
test quotient is finite-dimensional with an explicit bound. -/
def TraceGermDimensionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (m : H.Measures) (hc : m.Converges),
    (∀ i, IsSigmaCompact (Set.range (H.embed i))) →
    ∀ (J : Type s) (n : H.I → J → ℕ)
      (ρ : ∀ i k, MatrixRepresentation (H.C i).G (Fin (n i k))),
    (∀ i z k, (ρ i k).rationalMatrix (H.embed i z) = 1) →
    let π := fun i => orbitalTraces (H.C i) (n i) (ρ i)
    let p : H.Index → J → AtPlace F (Sum.inr v) := fun a => π a.1 a.2.val
    ∀ C, IsCompact C → ∀ R : ∀ i, Finset (H.C i).points,
    (∀ i x, π i x ∈ C → ∃ r ∈ R i, x ∈ orbitPatchSet (H := H) i ⊤ r) →
    letI : Fintype H.I := @Fintype.ofFinite _ H.finite
    let A := m.tests hc
    let Q := LocalTests A (regularNear A p C)
    FiniteDimensional ℂ Q ∧ Module.finrank ℂ Q ≤ ∑ i, (R i).card

end Langlands.Stabilization.Ordinary.Local
