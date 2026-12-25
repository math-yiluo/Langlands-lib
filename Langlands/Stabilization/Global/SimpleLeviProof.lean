import Langlands.Stabilization.Global.SimpleLevi

/-! # Symmetries and nested regular evaluations for a simple coordinate -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {Y V : StableSpace F} (laws : DescentLaws.{u})

private theorem Symmetries.Relates.value {B : Symmetries Y} {p q : Regular Y.φ} {a : ℂ}
    (h : B.Relates p q a) (g : Y.tests.Q)
    (hg : ∀ c ∈ B.members, c.action laws g = g) :
    Y.tests.eval q g = a * Y.tests.eval p g := by
  obtain ⟨c,hc,r,z,hpr,hrq,ha⟩ := h
  have he := c.eval laws p r hpr g
  rw [hg c hc] at he
  rw [Stable.eval_covariance Y.s laws.covariance Y.coherent r q z hrq g, he, ← mul_assoc, ha]

private theorem TargetLevi.SameOccurrence.eq {W W' : TargetLevi Y V} {B : Symmetries Y}
    (h : W.SameOccurrence W' B) (g : Y.tests.Q)
    (hg : ∀ c ∈ B.members, c.action laws g = g) : W.restrict laws g = W'.restrict laws g := by
  apply StableRestriction.eq_of_eval W.W V.s V.coherent V.central laws.stableSeparation
  intro q
  obtain ⟨p,z,hpq,hrel⟩ := h q
  rw [W.eval laws q g, Stable.eval_covariance V.s laws.covariance V.coherent _ _ z hpq,
    W'.eval laws p g]
  exact hrel.value laws g hg

private theorem TargetLevi.InducedSymmetries.fixed {W : TargetLevi Y V}
    {B : Symmetries Y} {C : Symmetries V} (h : W.InducedSymmetries B C)
    (g : Y.tests.Q) (hg : ∀ c ∈ B.members, c.action laws g = g)
    (c : Symmetry V) (hc : c ∈ C.members) :
    c.action laws (W.restrict laws g) = W.restrict laws g := by
  apply StableRestriction.eq_of_eval W.W V.s V.coherent V.central laws.stableSeparation
  intro q
  obtain ⟨p,hpq,hrel⟩ := h c hc q
  rw [c.eval laws p.val q.val hpq, W.eval laws p g, W.eval laws q g]
  exact (hrel.value laws g hg).symm

namespace LocalFamily
variable {Z : LocalFamily.{u,w} F} {e : Z.Ell}

private theorem atPair_heq (s : Z.Relevant e) (i : Z.Plus) (h : Z.pair e s = i)
    (g : (Z.upper e).tests.Q) :
    HEq ((Z.targetLevi e s).restrict laws g) ((Z.atPair e s i h).restrict laws g) := by
  subst i
  rfl

private theorem SimpleGeometry.restrictions (A : Z.Grading) (low : Z.LowerExists)
    (geo : A.TargetGeometry laws) (hs : Z.SimpleGeometry e) :
    Langlands.Stabilization.Global.SimpleRestrictions (Z.layers laws A low) e := by
  have fixed (g : (Z.upper e).tests.Q) (hg : g ∈ (Z.diagram laws).fixed (Z.top e)) :
      ∀ c ∈ (Z.sym (Z.top e)).members, c.action laws g = g :=
    fun c hc => hg _ ⟨c,hc,rfl⟩
  have irr (g : (Z.upper e).tests.Q) (hg : g ∈ (Z.diagram laws).fixed (Z.top e))
      (s : Z.Irrelevant e) : (Z.other e s).restrict laws g = 0 := by
    let V := Z.auxiliary e s
    apply StableRestriction.eq_of_eval (Z.other e s).W V.s V.coherent V.central laws.stableSeparation
    intro q
    obtain ⟨a,ha,hr⟩ := hs.irrelevant s q
    rw [(Z.other e s).eval laws q g, map_zero]
    have he := hr.value laws g (fixed g hg)
    by_contra hn
    exact ha (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))
  refine ⟨irr, ?_, ?_⟩
  · intro g hg s t h
    exact (atPair_heq laws s _ h g).trans
      (heq_of_eq ((hs.same s t h).eq laws g (fixed g hg)))
  · intro n g hg below s p hp hn
    constructor
    · apply geo e s p hp
      intro V W detect
      have hd : A.degree p = n := hn
      rw [hd] at detect
      apply detect
      rintro q ⟨hq,k,out⟩
      change V.tests.eval q (W.restrict laws ((Z.targetLevi e s).restrict laws g)) = 0
      refine (W.eval laws ⟨q,hq⟩ _).trans (((Z.targetLevi e s).eval laws ⟨_,k⟩ g).trans ?_)
      by_contra ne
      apply out
      constructor
      · intro r
        exact (Z.other e r).avoids_of_ne laws g (irr g hg r) _ ne
      · intro r p' h' hdeg
        exact (Z.targetLevi e r).avoids_of_ne laws g (below r p' h' hdeg) _ ne
    · rintro _ ⟨c,hc,rfl⟩
      exact (hs.induced s).fixed laws g (fixed g hg) c hc

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Global
open Langlands.Endoscopy.SimultaneousTransfer

theorem simpleLevi : SimpleLeviStatement := by
  intro F _ _ _ _ _ Z laws A low e geo hs
  exact hs.restrictions laws A low geo

end Langlands.Stabilization.Global
