import Langlands.Stabilization.Ordinary.Local.StableTraceGerms
import Langlands.Stabilization.Ordinary.Local.StableRegularLift

/-! # Simultaneous ordinary and stable lifting at a finite place -/

open CategoryTheory Filter Topology Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

/-- One linear section of the germ on a trace fiber preserves and reflects
stability, realizes stable values by stable rows, and preserves the values
of any prescribed finite family of tests. -/
def StableTraceLiftStatement : Prop :=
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
          let S := (LinearMap.ker T).dualAnnihilator
          ∀ [FiniteDimensional ℂ (LocalTests A L)] (g : Dist A →ₗ[ℂ] Dist A),
          IsGerm A L g → ∀ U ∈ L, ∀ E : Finset A.Q,
          ∃ V ∈ 𝓝 c, p ⁻¹' V ⊆ U ∧
            let W := p ⁻¹' V ∩ R
            (regularSpan A W ⊓ S).map g = geometricAt A L ⊓ S ∧
            ∃ σ : geometricAt A L →ₗ[ℂ] Dist A, ∀ δ,
              σ δ ∈ regularSpan A W ∧ g (σ δ) = δ.val ∧
              (∀ f ∈ E, σ δ f = δ.val f) ∧
              (δ.val ∈ S ↔ σ δ ∈ S) ∧
              (δ.val ∈ S → σ δ ∈ (regularSpan B W).map T.dualMap)

end Langlands.Stabilization.Ordinary.Local
