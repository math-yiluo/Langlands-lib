import Langlands.Stabilization.Ordinary.Local.OrbitalTraceParameter
import Langlands.Stabilization.Ordinary.Local.StableOrbitalMatching
import Langlands.Stabilization.Local.Weighted.StableGerm

/-! # Stable orbital rows and cutoffs for the ordinary weighted germ theory -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

/-- Coefficients of stable orbital summation, indexed by all regular classes. -/
def stableCoefficients {F : Type} [Field F] [NumberField F] {v : Place F}
    {H : LocalTestData v} (m : H.Measures) (hc : m.Converges)
    (D : ∀ i (a : H.Reg i), H.Representatives i a) (x : H.Index) : H.Index →₀ ℂ :=
  (stableRows m hc D).coeff ⟨x, Set.mem_univ _⟩

/-- The stable kernel and spans of the weighted germ theory are exactly
those given by the projection of orbital quotients. At a finite place
compact sets of trace parameters admit stable cutoffs. -/
def TraceStableRowsStatement : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (v : Place F) (H : LocalTestData v)
      (m : H.Measures) (hc : m.Converges) (D : ∀ i (a : H.Reg i), H.Representatives i a),
      let A := m.tests hc
      let B := m.stableTests hc D
      let s := stableCoefficients m hc D
      ∀ (T : A.Q →ₗ[ℂ] B.Q), (stableRows m hc D).IsTransfer T →
        (∀ i, stableRow A s i = T.dualMap (B.eval i)) ∧
        stableKernel A s = LinearMap.ker T ∧ stableDual A s = LinearMap.range T.dualMap ∧
        ∀ V, stableSpan A s V = (regularSpan B V).map T.dualMap) ∧
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (m : H.Measures) (hc : m.Converges)
    (D : ∀ i (a : H.Reg i), H.Representatives i a)
    (J : Type s) (n : H.I → J → ℕ)
    (ρ : ∀ i k, MatrixRepresentation (H.C i).G (Fin (n i k))),
    (∀ i z k, (ρ i k).rationalMatrix (H.embed i z) = 1) →
    let p : H.Index → J → AtPlace F (Sum.inr v) :=
      fun a => orbitalTraces (H.C a.1) (n a.1) (ρ a.1) a.2.val
    ∀ C, IsCompact C → StableCutoffs (m.tests hc) (stableCoefficients m hc D) p C

end Langlands.Stabilization.Ordinary.Local
