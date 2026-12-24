import Langlands.Stabilization.Ordinary.Local.TraceGermSpans
import Langlands.Stabilization.Ordinary.Local.RowGermCoordinates

/-! # Comparing ordinary and stable diagonal coefficients at a finite place -/

open CategoryTheory Filter Topology Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s w z

namespace Langlands.Stabilization.Ordinary.Local

/-- The ordinary and stable diagonal laws hold in the same test quotient.
The inclusion matrix of the stable part sends its germ coordinates to the
stable combinations of the ordinary germ coordinates. -/
def TraceDiagonalCoordinatesStatement : Prop :=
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
      let P := regularNear A p C ⊓ 𝓟 R
      let L := geometricAt A (regularNear A p C)
      let B := L ⊓ stableDual A s
      ∀ (g : Dist A →ₗ[ℂ] Dist A), ShalikaRepresentative A p C g →
        RowDiagonalLaw.{0,0,w} A P L A.eval g ∧
        RowDiagonalLaw.{0,0,z} A P B (stableRow A s) g ∧
        ∀ (Γ : Type w) (a : Module.Basis Γ ℂ L) (Δ : Type z) [Fintype Δ]
          (b : Module.Basis Δ ℂ B), ∀ᶠ i in P, ∀ k,
            ∑ t ∈ (s i).support, s i t * rowGermCoord a (g (A.eval t)) k =
              ∑ d, rowGermCoord b (g (stableRow A s i)) d * rowGermCoord a (b d).val k

end Langlands.Stabilization.Ordinary.Local
