import Langlands.Stabilization.Geometric.Descent.RationalPairLabels
import Langlands.Stabilization.Geometric.RationalUnipotentOrbitProof

/-! # Normalizing a rational pair to a fixed bounded lift -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {S : Finset (Place F)}
    {K : ∀ i, Levels (G.component i).G} {i : G.Index} {s : (G.component i).points}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ}

namespace RationalPair

variable (p : RationalPair G i s) (q : GlobalCentralExtension G Q)
    (z : rationalPoints q.kernel.Z.toGrp) (g : (G.component i).points)

/-- Simultaneous translation and rational conjugation, in that order. -/
def move : RationalPair G i (MulAut.conj g (rationalPoints.map (q.kernel.embed i) z * s)) where
  element := MulAut.conj g (rationalPoints.map (q.kernel.embed i) z * p.element)
  jordan := (q.kernel.hasSemisimplePart_embed i z p.jordan).conj g

theorem move_unipotentAt : (p.move q z g).unipotentAt S =
    MulAut.conj (G.rationalAt S i g) (p.unipotentAt S) := by
  rw [unipotentAt, unipotentAt, move]
  simp only [MulAut.conj_apply, map_mul, map_inv]
  group

theorem same_move (hz : z ∈ centralUnits S (q.kernel.embed i) (K i)) :
    SameRationalClass q S K ⟨i, s, p⟩ ⟨i, _, p.move q z g⟩ := by
  refine .of_conj z hz g ?_ 1 InNeutral.one ?_
  · rw [MulAut.conj_apply]
    group
  · rw [one_mul, move_unipotentAt]

theorem move_meets {L : Levels (G.component i).G}
    (hz : z ∈ centralUnits S (q.kernel.embed i) L) (hp : p.Meets S L) :
    (p.move q z g).Meets S L := by
  obtain ⟨a, ha⟩ := hp
  exact ⟨_, ((conjugatesOutside_centralUnit_iff (q.kernel.central i) hz p.element a).mpr ha).conj g⟩

end RationalPair

variable {j : G.Index} {t : (G.component j).points}

/-- Above a fixed quotient class every bounded lift gives representatives
with exactly that semisimple coordinate, preserving the outside test. -/
theorem RationalPair.normalize (p : RationalPair G i s) (ht : (G.component j).Semisimple t)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S (K j)) (hs : BoundedOutside S s) (hb : BoundedOutside S t)
    (hp : p.Meets S (K i))
    (he : RationalPairs.project q ⟨i, s, p⟩ = ⟨q.index j,
      RationalSS.ofPoint (rationalPoints.map (q.map j) t) (ht.map (q.map j))⟩) :
    ∃ a : RationalPair G j t, a.Meets S (K j) ∧ SameRationalClass q S K ⟨i, s, p⟩ ⟨j, t, a⟩ := by
  have hij : i = j := q.bijective.1 (congrArg Sigma.fst he)
  subst j
  have hclass : IsConj (rationalPoints.map (q.map i) t) (rationalPoints.map (q.map i) s) := by
    apply IsConj.symm
    apply ConjClasses.mk_eq_mk_iff_isConj.mp
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj he).2)
  obtain ⟨z, hz, hg⟩ := ((q.toCentralExtension.componentQuotient i).same_bounded_class_iff
    hS hK t s hb hs).mp hclass
  obtain ⟨g, hg⟩ := isConj_iff.mp hg.symm
  subst t
  exact ⟨p.move q z g, p.move_meets q z g hz hp, p.same_move q z g hz⟩

theorem InvariantRow.normalize (y : InvariantRow A) (X : InvariantTerm.{u,v,w,r} A e)
    (hK : HyperspecialOutside S (K X.i)) (hb : BoundedOutside S X.s)
    (hp : y.rep.pair.Meets S (K y.rep.i)) (hy : y.label = e) (he : y.fibre hy = X.fibre) :
    ∃ a : RationalPair G X.i X.s, a.Meets S (K X.i) ∧
      SameRationalClass q S K y.key ⟨X.i, X.s, a⟩ :=
  y.rep.pair.normalize X.semisimple y.rep.arch hK y.rep.boundedSS.descent hb hp
    (congrArg Subtype.val he)

end Langlands.Stabilization.Geometric.Descent
