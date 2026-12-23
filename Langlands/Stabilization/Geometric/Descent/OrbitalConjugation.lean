import Langlands.Stabilization.Geometric.Descent.OrbitDistributions
import Langlands.Stabilization.Geometric.OrbitalLift

/-! # Conjugation of orbital lifts on the local descendant -/

noncomputable section

open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.LocalDescendant

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {q : GlobalCentralExtension G Q} {j : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {k : H.Indices S} (d : LocalDescendant q x k)

/-- The quotient parametrizing the ordinary orbit in the height domain. -/
abbrev OrbitSpace (y : Z.domain S k) :=
  LeftQuotient (twistedCentralizer (MonoidHom.id _) y)

local instance orbitMeasurable (y : Z.domain S k) : MeasurableSpace (OrbitSpace y) := borel _

/-- Evaluate a coset at its conjugate of the base point. -/
def orbitPoint (y : Z.domain S k) : OrbitSpace y → Z.domain S k :=
  twistedOrbitFunction (MonoidHom.id _) y id

theorem orbitalLift_value_eq (y : Z.domain S k) (m : OrbitalLift.QuotientMeasure y)
    (f : T.space) : OrbitalLift.value m f = ∫ p : OrbitSpace y, f.val ⟨k, orbitPoint y p⟩ ∂m.ν := by
  unfold OrbitalLift.value orbitalIntegral twistedOrbitalIntegral
  apply integral_congr_ae
  filter_upwards with p
  exact Quotient.inductionOn p fun _ => rfl

/-- A change of variables between two orbital quotients over the given conjugation,
with the second quotient measure transported from the first. -/
structure OrbitalTransport (l : localLifts q x) {y z : Z.domain S k}
    (m : OrbitalLift.QuotientMeasure y) (n : OrbitalLift.QuotientMeasure z) where
  change : OrbitSpace y ≃ᵐ OrbitSpace z
  preserves : MeasurePreserving change m.ν n.ν
  conjugates : ∀ p, d.pointsEquiv (orbitPoint z (change p)).val =
    localLiftConjugation q x l (d.pointsEquiv (orbitPoint y p).val)

variable {d} {l : localLifts q x} {y z : Z.domain S k}
    {m : OrbitalLift.QuotientMeasure y} {n : OrbitalLift.QuotientMeasure z}

namespace OrbitalTransport

variable (P : d.OrbitalTransport l m n)

include P in
theorem value_eq {f t : T.space} (ht : ConjugateTest (d.testValues T) l f t) :
    OrbitalLift.value n f = OrbitalLift.value m t := by
  rw [orbitalLift_value_eq z n f, orbitalLift_value_eq y m t,
    ← P.preserves.integral_comp' (fun p => f.val ⟨k, orbitPoint z p⟩)]
  apply integral_congr_ae
  filter_upwards with p
  rw [← d.testValues_apply f, ← d.testValues_apply t, ht, P.conjugates]

variable (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))
    {a b : ↥(D.ΓunipAt k)} {r s : ℂˣ}

include P in
theorem scaled_eq (ha : ∀ t : T.space, OrbitalLift.value m t = (r : ℂ) * D.invariant a.val t)
    (hb : ∀ f : T.space, OrbitalLift.value n f = (s : ℂ) * D.invariant b.val f) :
    (r : ℂ) • D.invariant (h.translate l a).val = (s : ℂ) • D.invariant b.val := by
  ext f
  obtain ⟨t, ht⟩ := h.tests l f
  change (r : ℂ) * D.invariant (h.translate l a).val f = (s : ℂ) * D.invariant b.val f
  have he : D.invariant (h.translate l a).val f = D.invariant a.val t := h.translate_apply l a ht
  rw [he, ← ha, ← hb, P.value_eq ht]

include P in
theorem translate_eq (ha : ∀ t : T.space, OrbitalLift.value m t = (r : ℂ) * D.invariant a.val t)
    (hb : ∀ f : T.space, OrbitalLift.value n f = (s : ℂ) * D.invariant b.val f) :
    h.translate l a = b ∧ r = s := by
  have he := P.scaled_eq h ha hb
  have hab : h.translate l a = b := by
    apply Finset.singleton_injective
    apply orbit_support_eq (D.independent_invariantUnipAt k) r.ne_zero s.ne_zero
    rw [Finset.sum_singleton, Finset.sum_singleton]
    exact he
  refine ⟨hab, Units.ext ?_⟩
  rw [hab] at he
  exact smul_left_injective ℂ (D.invariant_ne_zero b.val) he

include P in
theorem orbitalRatio {c e : ζ.OrbitalClass S} (ha : D.orbital c = a.val) (hb : D.orbital e = b.val)
    (hm : D.OrbitalRatio c m r) (hn : D.OrbitalRatio e n s) :
    h.action (localLiftProjection q x l) a = b ∧ r = s := by
  rw [h.action_projection]
  apply P.translate_eq h
  · intro t
    rw [← ha, hm.value_eq]
  · intro f
    rw [← hb, hn.value_eq]

end OrbitalTransport
end Langlands.Stabilization.Geometric.Descent.LocalDescendant
