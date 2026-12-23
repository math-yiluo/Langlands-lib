import Langlands.Stabilization.Ordinary.Local.TraceGermLifts

/-! # Image of the regular support filter under the Shalika germ -/

open CategoryTheory Filter Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Filter

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

/-- Near the trace set, the Shalika germ takes the regular filter onto
the principal filter of the entire supported space. This also holds for
stable rows and stable distributions. -/
def TraceGermImageStatement : Prop :=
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
      ∀ C, IsCompact C → ∀ [FiniteDimensional ℂ (LocalTests A (regularNear A p C))],
        let L := supportedOn A p C
        geometricAt A (regularNear A p C) = L ∧
        ∀ (g : Dist A →ₗ[ℂ] Dist A), ShalikaRepresentative A p C g →
          (∀ X : Set (Dist A), ↑(regularSpan A R) ⊆ X →
            Filter.map g (nearIn A p C X) = 𝓟 (L : Set (Dist A))) ∧
          (∀ X : Set (Dist A), ↑(stableSpan A s R) ⊆ X → X ⊆ stableDual A s →
            Filter.map g (nearIn A p C X) = 𝓟 (↑(L ⊓ stableDual A s) : Set (Dist A)))

end Langlands.Stabilization.Ordinary.Local
