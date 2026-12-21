import Langlands.Endoscopy.TwistedAubert.OrdinaryTerminal
import Langlands.Endoscopy.CoTempered.MixedDualAt
import Langlands.Endoscopy.CoTempered.MixedProduct

/-! # Ruling out a splitting by returning to the original GL representations -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open Aubert.ActualCutComplex CoTempered.MixedTransition
universe u v
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n k : ℕ}
    {X Y Z U V W : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

namespace DualAt

private theorem leftInverse (hU : letI := D.topology; U.HasFiniteLength)
    (hV : letI := D.topology; V.HasFiniteLength) (k : ℕ) : letI := D.topology
    ∀ (i : U.representation.IntertwiningMap V.representation)
      (r : V.representation.IntertwiningMap U.representation),
      (∀ x, r (i x) = x) → Function.LeftInverse (terminalMap.{u,v} D hV hU r k)
        (terminalMap.{u,v} D hU hV i k) := by
  let := D.topology
  intro i r hr x
  have he : r.comp i = Representation.IntertwiningMap.id _ := by
    apply Representation.IntertwiningMap.ext
    exact LinearMap.ext hr
  have h := (terminalMap_comp.{u,v} D hU hV hU i r k).symm
  rw [he,terminalMap_id] at h
  exact congrArg (fun t => t x) h

/-- Change the source model of an ordinary terminal comparison. -/
theorem sourceEquiv (h : DualAt.{u,v} D U X k)
    (e : letI := D.topology; V.representation.Equiv U.representation) :
    DualAt.{u,v} D V X k := by
  let := D.topology
  obtain ⟨hU,⟨t⟩⟩ := h
  have hV : V.HasFiniteLength := Derivative.hasFiniteLength_of_equiv e.symm hU
  have hl := leftInverse (D := D) hV hU k e.toIntertwiningMap e.symm.toIntertwiningMap
    e.symm_apply_apply
  have hr := leftInverse (D := D) hU hV k e.symm.toIntertwiningMap e.toIntertwiningMap
    e.apply_symm_apply
  exact ⟨hV,⟨((terminalMap.{u,v} D hV hU e.toIntertwiningMap k).ofBijective
    ⟨hl.injective,hr.surjective⟩).trans t⟩⟩

/-- The terminal models of a split inclusion are again a retract pair. -/
theorem retract (hX : DualAt.{u,v} D U X k) (hY : DualAt.{u,v} D V Y k) :
    letI := D.topology
    ∀ (i : U.representation.IntertwiningMap V.representation)
      (r : V.representation.IntertwiningMap U.representation), (∀ x, r (i x) = x) →
    ∃ (j : X.representation.IntertwiningMap Y.representation)
      (t : Y.representation.IntertwiningMap X.representation), ∀ x, t (j x) = x := by
  let := D.topology
  intro i r hr
  obtain ⟨hU,⟨f⟩⟩ := hX
  obtain ⟨hV,⟨g⟩⟩ := hY
  let I := terminalMap.{u,v} D hU hV i k
  let R := terminalMap.{u,v} D hV hU r k
  have h : Function.LeftInverse R I := leftInverse (D := D) hU hV k i r hr
  refine ⟨g.toIntertwiningMap.comp (I.comp f.symm.toIntertwiningMap),
    f.toIntertwiningMap.comp (R.comp g.symm.toIntertwiningMap), fun x => ?_⟩
  change f (R (g.symm (g (I (f.symm x))))) = x
  rw [g.symm_apply_apply,h _,f.apply_symm_apply]

end DualAt

namespace Original

/-- Even a different copy of the simple subrepresentation cannot split off. -/
theorem no_retract (s : Original.{u,v} D n X Y Z) : letI := D.topology
    ¬ ∃ (j : X.representation.IntertwiningMap Y.representation)
      (r : Y.representation.IntertwiningMap X.representation), ∀ x, r (j x) = x := by
  let := D.topology
  rintro ⟨j,r,hr⟩
  let : X.representation.IsIrreducible := s.simpleX
  let : Nontrivial X := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n E.Carrier))
    X.representation.asModule
  have h0 : r.comp s.i = 0 := by
    rcases Representation.IsIrreducible.bijective_or_eq_zero (r.comp s.i) with h | h
    · let f := (r.comp s.i).ofBijective h
      exact (s.extension.nonsplit ⟨f.symm.toIntertwiningMap.comp r, f.symm_apply_apply⟩).elim
    · exact h
  obtain ⟨c,hc⟩ := s.scalar (j.comp r)
  have e (y : Y) : j (r y) = c • y := congrArg (fun t => t y) hc
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  have hi : s.i x ≠ 0 := fun h => hx (s.exact.1 (h.trans (map_zero s.i).symm))
  have hz : r (s.i x) = 0 := congrArg (fun t => t x) h0
  have h := e (s.i x)
  rw [hz,map_zero] at h
  have hc0 := (smul_eq_zero.mp h.symm).resolve_right hi
  have hj := e (j x)
  rw [hr,hc0,zero_smul] at hj
  exact hx (by rw [← hr x,hj,map_zero])

/-- Any short exact sequence whose first two terms return to `X` and `Y`
in the same cut degree is nonsplit. The quotient needs no return comparison. -/
def extensionOfReturn (s : Original.{u,v} D n X Y Z)
    (hX : DualAt.{u,v} D U X k) (hY : DualAt.{u,v} D V Y k)
    (t : InputSequence.{u,v} D n U V W) : letI := D.topology
    Extension U.representation V.representation W.representation :=
  letI := D.topology
  { j := t.i
    q := t.q
    inj := t.exact.1
    surj := t.exact.2.1
    exactness := t.exact.2.2
    nonsplit := by
      rintro ⟨r,hr⟩
      exact s.no_retract (hX.retract hY t.i r hr) }

end Original
end Langlands.Endoscopy.TwistedAubert.GLComplex
