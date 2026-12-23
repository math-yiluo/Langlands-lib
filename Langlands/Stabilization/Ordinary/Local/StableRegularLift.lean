import Langlands.Stabilization.Ordinary.Local.LeviOrbitalDetection
import Langlands.Stabilization.Ordinary.Local.StableOrbitalMatching

/-! # Stable regular lifts in an ambient group -/

open CategoryTheory Filter Topology Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- Near a fiber of a continuous geometric class invariant, the ordinary
Levi germ maps the span of stable evaluations at ambient strongly regular
points onto the local stable dual, viewed in the ordinary dual. -/
def StableRegularLiftStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (H : LocalTestData v)
    (G : H.I → Component (AtPlace F v)) (j : ∀ i, (H.C i).G ⟶ (G i).G),
    (∀ i, IsLeviIn (j i)) → ∀ (m : H.Measures) (hc : m.Converges), m.Coherent →
    ∀ (D : ∀ i (a : H.Reg i), H.Representatives i a)
      (Y : Type s) [TopologicalSpace Y] (p : H.Index → Y),
      (∀ i, Continuous (fun a : H.Reg i => p ⟨i, a⟩)) →
      (∀ i (x y : H.Reg i), geometricConjugate (Iso.refl (H.C i).G) x.val y.val →
        p ⟨i, y⟩ = p ⟨i, x⟩) → ∀ c : Y,
      let L := classFilter p c
      let R := {a : H.Index | (G a.1).StronglyRegular (rationalPoints.map (j a.1) a.2.val)}
      let A := m.tests hc
      let B := m.stableTests hc D
      ∀ (T : A.Q →ₗ[ℂ] B.Q), (stableRows m hc D).IsTransfer T →
        ∀ [FiniteDimensional ℂ (LocalTests A L)], FiniteDimensional ℂ (LocalTests B L) ∧
          ∀ (g : Dist A →ₗ[ℂ] Dist A), IsGerm A L g → ∀ U ∈ L,
          ∃ V ∈ 𝓝 c, p ⁻¹' V ⊆ U ∧
            let W := p ⁻¹' V ∩ R
            (regularSpan B W).map T.dualMap ≤ regularSpan A W ∧
            ((regularSpan B W).map T.dualMap).map g = (geometricAt B L).map T.dualMap

end Langlands.Stabilization.Ordinary.Local
