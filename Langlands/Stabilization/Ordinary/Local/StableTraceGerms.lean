import Langlands.Stabilization.Ordinary.Local.LeviOrbitalDetection
import Langlands.Stabilization.Ordinary.Local.OrbitalTraceParameter
import Langlands.Stabilization.Ordinary.Local.StableOrbitalMatching

/-! # Stable distributions supported at a trace fiber of a rational Levi -/

open CategoryTheory Filter Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

/-- At a finite place, stable vanishing on ambient strongly regular points
near a trace fiber allows replacement by a globally unstable test without
changing the invariant germ. Dually, stability and support can be imposed
in either order. -/
def StableTraceGermsStatement : Prop :=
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
      let B := m.stableTests hc D
      ∃ T : A.Q →ₗ[ℂ] B.Q, (stableRows m hc D).IsTransfer T ∧
        (∀ f : H.Test, T (A.classOf f) = B.classOf f) ∧
        ∀ c, let L := classFilter p c
          (∀ f : A.Q, (∀ᶠ k in L, k ∈ R → B.eval k (T f) = 0) ↔
            ∃ g : H.Test, B.classOf g = 0 ∧ ∀ δ ∈ geometricAt A L, δ f = δ (A.classOf g)) ∧
          geometricAt A L ⊓ (LinearMap.ker T).dualAnnihilator = (geometricAt B L).map T.dualMap

end Langlands.Stabilization.Ordinary.Local
