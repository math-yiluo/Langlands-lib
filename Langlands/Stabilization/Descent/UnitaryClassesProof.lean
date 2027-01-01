import Langlands.Stabilization.Descent.UnitaryClasses
import Langlands.Stabilization.TwistedElliptic.StableConjugacyProof

/-! # The normalized descent pair of the unitary identity -/

namespace Langlands.Stabilization.Descent.PrenormParameters

open TwistedElliptic
open scoped CategoryTheory.MonObj

/-- The positive readout gives the descent label of the stable orbit of `1`,
with the same torus coordinates and the same based lifts. -/
theorem unitaryClasses : UnitaryClassesStatement := by
  intro C E M K J H x p hp
  have ha : (J.point (unitaryPoint C)).val = (1 : C.G.rationalPoints) :=
    J.point_val (unitaryPoint C)
  have hq := J.compute (unitaryPoint C) x p hp.1
  refine ⟨ha, ?_, ⟨(H.normalized p.val).mpr p.property, hq.symm⟩, ?_, ?_, ?_⟩
  · exact (J.ordinary _).trans (congrArg J.chiDesc (J.classes_mk (unitaryPoint C)))
  · have hm : (K.pair p.val).mu = E.mu := (K.mu p.val).trans hp.2.1
    exact (congrArg E.ab hm).trans (E.ab.apply_symm_apply _)
  · intro σ
    have hσ := hp.2.2 σ
    rw [← K.omega p.val σ] at hσ
    exact hσ
  · intro b
    rw [← hq, J.chiDesc.injective.eq_iff, ← ha]
    have e := (stableConjugacy C.hG C.θ).1
    constructor
    · intro h
      have hb : b ∈ (orbitClass b).val := e.refl b.val
      rw [h] at hb
      exact hb
    · intro h
      exact Subtype.ext (Set.ext fun _ =>
        ⟨fun ht => e.trans h ht, fun ht => e.trans (e.symm h) ht⟩)

end Langlands.Stabilization.Descent.PrenormParameters
