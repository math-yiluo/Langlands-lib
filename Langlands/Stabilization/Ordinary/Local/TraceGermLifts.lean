import Langlands.Stabilization.Ordinary.Local.TraceStableRows
import Langlands.Stabilization.Ordinary.Local.LeviOrbitalDetection
import Langlands.Stabilization.Local.Weighted.GermComparison

/-! # Regular lifts for comparison of weighted germs -/

open CategoryTheory Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

/-- The two lifting hypotheses for comparison of weighted germs hold on
ordinary and stable regular spans in the ambient regular locus. Proximity
is measured on geometric distributions supported near the trace set. -/
def TraceGermLiftsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F))
    (G : H.I → Component (AtPlace F (Sum.inr v))) (j : ∀ i, (H.C i).G ⟶ (G i).G),
    (∀ i, IsLeviIn (j i)) → ∀ (m : H.Measures) (hc : m.Converges), m.Coherent →
    ∀ (D : ∀ i (a : H.Reg i), H.Representatives i a)
      (J : Type s) (n : H.I → J → ℕ)
      (ρ : ∀ i k, MatrixRepresentation (H.C i).G (Fin (n i k))),
      (∀ i z k, (ρ i k).rationalMatrix (H.embed i z) = 1) →
      let p : H.Index → J → AtPlace F (Sum.inr v) :=
        fun a => orbitalTraces (H.C a.1) (n a.1) (ρ a.1) a.2.val
      let R := {a : H.Index | (G a.1).StronglyRegular (rationalPoints.map (j a.1) a.2.val)}
      let A := m.tests hc
      let s := stableCoefficients m hc D
      stableSpan A s R ≤ regularSpan A R ⊓ stableDual A s ∧
      ∀ C, IsCompact C →
        ShalikaRepresentative A p C (shalikaProjection A p C) ∧
        ∀ [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
          (g : Dist A →ₗ[ℂ] Dist A), ShalikaRepresentative A p C g →
          HasGermLifts A p C (regularSpan A R) (supportedOn A p C) g ∧
          HasGermLifts A p C (stableSpan A s R) (supportedOn A p C ⊓ stableDual A s) g

end Langlands.Stabilization.Ordinary.Local
