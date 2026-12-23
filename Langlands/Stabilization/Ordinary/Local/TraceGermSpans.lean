import Langlands.Stabilization.Ordinary.Local.TraceStableRows
import Langlands.Stabilization.Ordinary.Local.LeviOrbitalDetection
import Langlands.Stabilization.Local.Weighted.GermComparison

/-! # Generating the singular spaces by individual regular rows -/

open CategoryTheory Filter Topology Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

/-- Ambient regular rows under a Shalika representative generate the supported
space in every neighborhood. Stable rows generate the supported stable space
in every sufficiently small neighborhood. Equivalently one can test subspace
inclusions on individual rows sufficiently near the trace set. -/
def TraceGermSpansStatement : Prop :=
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
        let S := L ⊓ stableDual A s
        ∀ (g : Dist A →ₗ[ℂ] Dist A), ShalikaRepresentative A p C g →
          (∀ U ∈ 𝓝ˢ C, Submodule.span ℂ ((g ∘ A.eval) '' (p ⁻¹' U ∩ R)) = L) ∧
          (∃ W ∈ 𝓝ˢ C, ∀ U ∈ 𝓝ˢ C, U ⊆ W →
            Submodule.span ℂ ((g ∘ stableRow A s) '' (p ⁻¹' U ∩ R)) = S) ∧
          ∀ N : Submodule ℂ (Dist A),
            (L ≤ N ↔ ∀ᶠ i in regularNear A p C, i ∈ R → g (A.eval i) ∈ N) ∧
            (S ≤ N ↔ ∀ᶠ i in regularNear A p C, i ∈ R → g (stableRow A s i) ∈ N)

end Langlands.Stabilization.Ordinary.Local
