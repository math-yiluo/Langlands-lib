import Langlands.Stabilization.Ordinary.Local.TraceStableRows
import Langlands.Stabilization.Local.Weighted.GermComparison

/-! # Localizing the span of regular orbital distributions at finite places -/

open Filter Topology Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

/-- On either regular span the support filter at a compact trace set is
obtained by restricting the indices to smaller and smaller neighborhoods
before taking the span. The allowed regular indices can be arbitrary. -/
def TraceSpanFilterStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (m : H.Measures) (hc : m.Converges)
    (D : ∀ i (a : H.Reg i), H.Representatives i a)
    (J : Type s) (n : H.I → J → ℕ)
    (ρ : ∀ i k, MatrixRepresentation (H.C i).G (Fin (n i k))),
    (∀ i z k, (ρ i k).rationalMatrix (H.embed i z) = 1) →
    let p : H.Index → J → AtPlace F (Sum.inr v) :=
      fun a => orbitalTraces (H.C a.1) (n a.1) (ρ a.1) a.2.val
    let A := m.tests hc
    let s := stableCoefficients m hc D
    ∀ C, IsCompact C → ∀ R : Set H.Index,
      nearIn A p C (regularSpan A R) =
        (𝓝ˢ C).lift' (fun U => (regularSpan A (p ⁻¹' U ∩ R) : Set (Dist A))) ∧
      nearIn A p C (stableSpan A s R) =
        (𝓝ˢ C).lift' (fun U => (stableSpan A s (p ⁻¹' U ∩ R) : Set (Dist A)))

end Langlands.Stabilization.Ordinary.Local
