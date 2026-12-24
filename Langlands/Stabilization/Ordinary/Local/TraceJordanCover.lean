import Langlands.Stabilization.Ordinary.Local.OrbitPatch
import Langlands.Stabilization.Ordinary.Local.OrbitalTraceParameter

/-! # Covering full trace fibers by products of Jordan components -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

/-- A finite list of semisimple representatives for each specified trace value,
up to rational conjugation and the given central translations. -/
def CoversSemisimpleTraces {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
    {H : LocalTestData (Sum.inr v : Place F)} (i : H.I) {J : Type s}
    (π : (H.C i).points → J) (D : Finset J) (S : J → Finset (H.C i).points) : Prop :=
  ∀ t ∈ D, ∀ x, (H.C i).Semisimple x → π x = t →
    ∃ a ∈ S t, (H.C i).Semisimple a ∧ x ∈ orbitPatchSet (H := H) i ⊤ a

/-- Finite covers of the commuting unipotents by conjugation under the full
rational centralizer of each relevant semisimple representative. -/
def CoversCentralizerUnipotents {K : Type} [Field K] [CharZero K] (C : Component K)
    {J : Type s} (D : Finset J) (S : J → Finset C.points) (U : C.points → Finset C.points) : Prop :=
  ∀ t ∈ D, ∀ a ∈ S t, C.Semisimple a → ∀ u, C.Unipotent u → Commute a u →
    ∃ b ∈ U a, ∃ h, Commute a h ∧ u = h⁻¹ * b * h

/-- Finite semisimple and centralizer-unipotent covers give an explicit
upper bound on the number of orbits needed to cover the entire preimage. -/
def TraceJordanCoverStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (i : H.I)
    (J : Type s) (n : J → ℕ) (ρ : ∀ k, MatrixRepresentation (H.C i).G (Fin (n k))),
    let π := orbitalTraces (H.C i) n ρ
    ∀ (D : Finset (J → AtPlace F (Sum.inr v)))
      (S : (J → AtPlace F (Sum.inr v)) → Finset (H.C i).points)
      (U : (H.C i).points → Finset (H.C i).points),
    CoversSemisimpleTraces (H := H) i π D S → CoversCentralizerUnipotents (H.C i) D S U →
    ∃ R : Finset (H.C i).points, R.card ≤ ∑ t ∈ D, ∑ a ∈ S t, (U a).card ∧
      ∀ x, π x ∈ D → ∃ r ∈ R, x ∈ orbitPatchSet (H := H) i ⊤ r

end Langlands.Stabilization.Ordinary.Local
