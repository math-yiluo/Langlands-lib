import Langlands.Stabilization.Ordinary.Local.TraceGermDimension
import Langlands.Stabilization.Ordinary.Local.TraceJordanCover
import Langlands.Endoscopy.Global.TransferSetup

/-! # The dimension of ordinary trace germs from finite Jordan lists -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- Dimension bound by the total number of pairs in the componentwise
semisimple and commuting unipotent lists over the specified trace values. -/
def JordanGermBound {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
    (H : LocalTestData (Sum.inr v : Place F)) : Prop :=
  ∀ (m : H.Measures) (hc : m.Converges) (J : Type s) (n : H.I → J → ℕ)
    (ρ : ∀ i k, MatrixRepresentation (H.C i).G (Fin (n i k))),
    (∀ i z k, (ρ i k).rationalMatrix (H.embed i z) = 1) →
    let π := fun i => orbitalTraces (H.C i) (n i) (ρ i)
    let p : H.Index → J → AtPlace F (Sum.inr v) := fun a => π a.1 a.2.val
    ∀ (D : Finset (J → AtPlace F (Sum.inr v)))
      (S : ∀ i, (J → AtPlace F (Sum.inr v)) → Finset (H.C i).points)
      (U : ∀ i, (H.C i).points → Finset (H.C i).points),
    (∀ i, CoversSemisimpleTraces (H := H) i (π i) D (S i)) →
    (∀ i, CoversCentralizerUnipotents (H.C i) D (S i) (U i)) →
    letI : Fintype H.I := @Fintype.ofFinite _ H.finite
    let A := m.tests hc
    let Q := LocalTests A (regularNear A p ↑D)
    FiniteDimensional ℂ Q ∧
      Module.finrank ℂ Q ≤ ∑ i, ∑ t ∈ D, ∑ a ∈ S i t, (U i a).card

/-- The bound applies with closed central images. In particular it holds for
the actual source of ordinary transfer at any finite place. -/
def JordanGermDimensionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F),
    (∀ H : LocalTestData (Sum.inr v : Place F),
      (∀ i, IsClosed (Set.range (H.embed i))) → JordanGermBound.{s} H) ∧
    (∀ (G : GlobalKGroup F) (Z : GlobalCentralTorus G) (ζ : Z.Character)
      (K : TransferLevels G), JordanGermBound.{s} (K.tests ζ (.inr v)))

end Langlands.Stabilization.Ordinary.Local
