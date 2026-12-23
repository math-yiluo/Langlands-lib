import Langlands.Representation.Aubert.Twisted.LeviTransport

/-! # Component transport through the term isomorphisms of a face -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.Twisted
open General General.FaceStage Jacquet.Localization CutComplex

variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]
  {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G}

/-- A face preserved by compatible automorphisms. The comparison representative
is allowed to change by an element of every parabolic on the face. -/
structure FaceAction (E : Comparison C D) where
  inner : FamilyTwist C.P C.M C.U
  outer : FamilyTwist D.P D.M D.U
  levi : LeviCompatibility E.Q E.N E.b outer.θ inner.θ
  roots : ∀ i, outer.a (E.e i) = E.e (inner.a i)
  translate : ∀ t, E.n⁻¹ * outer.θ E.n ∈ D.P (face E.e t)

namespace FaceAction
variable {E : Comparison C D} (H : FaceAction E)
  {X Y : SmoothRep.{0,uG,max uI uG uV} ℂ G} (T : Transport H.outer.θ X Y)

/-- Component transport on the restricted coefficient in Levi coordinates. -/
def restricted : Transport H.inner.θ (E.restrict.{uI,uG,uV}.obj X)
    (E.restrict.{uI,uG,uV}.obj Y) :=
  H.levi.restrict E.dec E.closed T

/-- Transport on the source of the term isomorphism, before the face coefficient. -/
def staged {s t : Finset ι} (hst : s.map H.inner.a.toEmbedding = t) :
    Transport H.outer.θ ((E.sourceTerm.{uI,uG,uV} s).obj X) ((E.sourceTerm.{uI,uG,uV} t).obj Y) :=
  LeviCompatibility.induce.{uG,max uI uV} H.levi E.dec E.closed
    (Transport.term.{uI,uG,uV} C H.inner (H.restricted.{uI,uG,uV} T) hst)

omit [LinearOrder ι] in
theorem face_eq {s t : Finset ι} (hst : s.map H.inner.a.toEmbedding = t) :
    (face E.e s).map H.outer.a.toEmbedding = face E.e t :=
  (map_face E.e H.inner.a H.outer.a H.roots s).trans (congrArg (face E.e) hst)

private theorem eval_shift {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
    (hc : IsClosed (U : Set G)) (hδ : IsUnimodularModulus U hc)
    (A : SmoothRep.{0,uG,max uG uV} ℂ G) (f : (inductionJacquetFunctor.{uG,uV} h hc).obj A)
    (g : G) (p : P) (a : A)
    (ha : termEval.{uG,uV} h hc A f (p * g) = Jacquet.Localization.mk A.representation U 1 a) :
    termEval.{uG,uV} h hc A f g =
      Jacquet.Localization.mk A.representation U 1 (A.representation (p : G)⁻¹ a) := by
  have he : termEval.{uG,uV} h hc A f ((↑(p⁻¹ : P) : G) * ((p : G) * g)) =
      coeff.{uG,uV} h hc A p⁻¹ (termEval.{uG,uV} h hc A f (p * g)) :=
    f.1.2 p⁻¹ _
  rw [Subgroup.coe_inv, inv_mul_cancel_left, ha, coeff_mk.{uG,uV} h hc hδ] at he
  exact he

omit [LinearOrder ι] in
private theorem staged_eval {s t : Finset ι} (hst : s.map H.inner.a.toEmbedding = t)
    (f : (E.sourceTerm.{uI,uG,uV} s).obj X) (g : G) :
    stagedEval.{uG,max uI uV} E.dec E.closed E.b E.n (C.dec t) (C.closed t) Y
        ((H.staged.{uI,uG,uV} T hst).lin f) (E.n⁻¹ * H.outer.θ E.n * g) =
      valueMap.{uI,uG,max uI uV} H.inner _ _ (H.restricted.{uI,uG,uV} T).lin
        (H.restricted.{uI,uG,uV} T).comm hst
        (stagedEval.{uG,max uI uV} E.dec E.closed E.b E.n (C.dec s) (C.closed s) X f
          (H.outer.θ.symm g)) := by
  unfold stagedEval
  change valueMap.{uI,uG,max uI uV} H.inner _ _ (H.restricted.{uI,uG,uV} T).lin
      (H.restricted.{uI,uG,uV} T).comm hst
      (termEval.{uG,max uI uV} (C.dec s) (C.closed s) (E.restrict.{uI,uG,uV}.obj X)
        (coarseEval.{uG,max uI uV} E.dec E.closed E.b
          ((inductionJacquetFunctor.{uG,max uI uV} (C.dec s) (C.closed s)).obj
            (E.restrict.{uI,uG,uV}.obj X)) f
          (H.outer.θ.symm (E.n * (E.n⁻¹ * H.outer.θ E.n * g)))) (H.inner.θ.symm 1)) = _
  rw [← mul_assoc E.n, mul_inv_cancel_left, map_mul, H.outer.θ.symm_apply_apply, map_one]

omit [LinearOrder ι] in
/-- The unsigned square on each normalized term commutes before taking the terminal quotient. -/
theorem component {s t : Finset ι} (hst : s.map H.inner.a.toEmbedding = t)
    (f : (E.sourceTerm.{uI,uG,uV} s).obj X) :
    (Transport.term.{uI,uG,uV} D H.outer T (H.face_eq hst)).lin
        (SmoothRep.hom ((E.component.{uI,uG,uV} s).hom.app X) f) =
      SmoothRep.hom ((E.component.{uI,uG,uV} t).hom.app Y)
        ((H.staged.{uI,uG,uV} T hst).lin f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change valueMap.{uI,uG,max uI uV} H.outer X Y T.lin T.comm (H.face_eq hst)
      (termEval.{uG,max uI uV} (D.dec (face E.e s)) (D.closed (face E.e s)) X
        (SmoothRep.hom ((E.component.{uI,uG,uV} s).hom.app X) f) (H.outer.θ.symm g)) =
    termEval.{uG,max uI uV} (D.dec (face E.e t)) (D.closed (face E.e t)) Y
      (SmoothRep.hom ((E.component.{uI,uG,uV} t).hom.app Y) ((H.staged.{uI,uG,uV} T hst).lin f)) g
  obtain ⟨a, ha⟩ := doubleClass_surjective E.dec E.closed E.b (C.U s) X
    (stagedEval.{uG,max uI uV} E.dec E.closed E.b E.n (C.dec s) (C.closed s) X f (H.outer.θ.symm g))
  let p : D.P (face E.e t) := ⟨E.n⁻¹ * H.outer.θ E.n, H.translate t⟩
  have hp : (p : G)⁻¹ * E.n⁻¹ = H.outer.θ E.n⁻¹ := by
    change (E.n⁻¹ * H.outer.θ E.n)⁻¹ * E.n⁻¹ = _
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one, map_inv]
  erw [E.component_eval.{uI,uG,uV}, ← ha, collapse_doubleClass, valueMap_mk, T.comm, ← hp,
    Y.representation.map_mul, Module.End.mul_apply]
  symm
  apply eval_shift.{uG,max uI uV} _ _ (D.unimod _) Y _ g p
  erw [E.component_eval.{uI,uG,uV}, H.staged_eval.{uI,uG,uV} T hst, ← ha]
  rfl

end FaceAction
end Langlands.Aubert.Twisted
