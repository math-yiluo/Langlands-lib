import Langlands.Endoscopy.Weighted.ClassMotion
import Langlands.Endoscopy.Weighted.InducedOrbitRows

/-! # Motions on an ordinary class quotient and its orbital distributions -/

noncomputable section
open Filter Topology MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
namespace Langlands.Endoscopy.Weighted.OrbitalTranslation.Rational

universe u v s
variable {B : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {q : B.Index → C}
  {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
  {P : TwistedSpace G X} {dg : Measure G} {p : B.Index → X} {ω : G →* ℂˣ}
  {T : Type*} [Group T] [TopologicalSpace T] {A : Rational B P dg ω p}
  {z : T →* G}

/-- A class quotient of the whole point space and a regular transversal.
Translation preserves the equivalence relation before choosing labels. -/
structure LabelSpace (A : Rational B P dg ω p) (q : B.Index → C) (z : T →* G) where
  top : P.IsTopological
  cont : Continuous z
  central : ∀ t, z t ∈ Subgroup.center G
  regular : Set X
  covers : ∀ x, x ∈ regular ↔ ∃ i, P.IsConjugate ⊤ x (p i)
  stable : ∀ t, Set.MapsTo (P.left (z t)) regular regular
  π : X → C
  quotient : IsQuotientMap π
  label : ∀ i, q i = π (p i)
  invariant : ∀ g x, π (P.conj g x) = π x
  respects : ∀ t x y, π x = π y → π (P.left (z t) x) = π (P.left (z t) y)
  tests : ∀ f, IsLocallyConstant (A.chart.fn f) ∧ HasCompactSupport (A.chart.fn f)
  preserved : ∀ t, A.chart.Preserved P (z t)
  transport : ∀ t i j, P.IsConjugate ⊤ (P.left (z t) (p i)) (p j) →
    ∃ g, (A.orbit i).Transport (A.orbit j) (z t) g

namespace LabelSpace
variable (L : A.LabelSpace q z)

def action (t : T) (c : C) : C := L.π (P.left (z t) (Function.surjInv L.quotient.surjective c))

theorem action_apply (t : T) (x : X) : L.action t (L.π x) = L.π (P.left (z t) x) :=
  L.respects t _ _ (Function.surjInv_eq _ _)

theorem action_one (c : C) : L.action 1 c = c := by
  obtain ⟨x, rfl⟩ := L.quotient.surjective c
  rw [L.action_apply, map_one, P.one_left]

theorem action_mul (t r : T) (c : C) : L.action (t * r) c = L.action t (L.action r c) := by
  obtain ⟨x, rfl⟩ := L.quotient.surjective c
  rw [L.action_apply, L.action_apply, L.action_apply, map_mul, P.mul_left]

theorem continuous [LocallyCompactSpace T] : Continuous (fun v : T × C => L.action v.1 v.2) := by
  apply L.quotient.continuous_lift_prod_right
  simp only [L.action_apply]
  exact L.quotient.continuous.comp (L.top.continuous_left.comp ((L.cont.comp continuous_fst).prodMk
    continuous_snd))

include L in
theorem coverage (t : T) : Covers P ⊤ (z t) p p := by
  apply Covers.of_loci L.covers L.covers
  intro x
  refine ⟨fun hx => ?_, fun hx => L.stable t hx⟩
  have h := L.stable t⁻¹ hx
  rwa [map_inv, ← P.mul_left, inv_mul_cancel, P.one_left] at h

/-- On the chosen chart the moving representative carries the character of
its conjugator. The distribution and label translations use the same motion. -/
theorem translations [SecondCountableTopology G] [LocallyCompactSpace T] [LocallyCompactSpace G] [dg.IsHaarMeasure] :
    ∃ (a : T → OrbitalTranslation B) (U : Motion q a P), U.z = z ∧ U.label = L.action ∧
      U.chart = A.chart ∧ ∀ t i, ∃ g, p ((a t).index i) = P.conj g (P.left (z t) (p i)) ∧
        (a t).factor i = ω g := by
  choose a ha hi using fun t => A.translation (L.central t) (L.preserved t) (L.coverage t) (L.transport t)
  have hq (t : T) (i : B.Index) : q ((a t).index i) = L.action t (q i) := by
    obtain ⟨g, hg, _⟩ := hi t i
    rw [L.label, L.label, hg, L.invariant, L.action_apply]
  exact ⟨a, ⟨L.top, z, L.cont, A.chart, L.tests, fun t f => by rw [ha, A.chart.fn_pull],
    L.action, L.continuous, hq⟩, rfl, rfl, rfl, hi⟩

end LabelSpace
end Langlands.Endoscopy.Weighted.OrbitalTranslation.Rational
