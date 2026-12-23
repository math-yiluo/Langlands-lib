import Langlands.Representation.Aubert.Twisted.FaceComponent

/-! # Generators of the induced terminal quotient on a face -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory
universe uI uG uV uC vC

namespace Langlands.Aubert.Twisted
open General General.FaceStage CutComplex

variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]

private theorem quotient_hom_ext {J : Type uC} [Category.{vC} J]
    (A : SignedQuotients.{uI,uG,uV,uC,vC} ι J B)
    (F : SmoothRep.{0,uG,uV} ℂ B ⥤ SmoothRep.{0,uG,uV} ℂ G) [F.Additive]
    (hF : Derivative.Mirabolic.MapsShortExactIntertwiners F)
    (X : J) (k : ℕ) {Y : SmoothRep.{0,uG,uV} ℂ G}
    {f g : F.obj ((A.quotient k).obj X) ⟶ Y}
    (h : ∀ s : {s : Finset ι // s.card = k},
      F.map ((A.inc s ≫ A.π k).app X) ≫ f = F.map ((A.inc s ≫ A.π k).app X) ≫ g) :
    f = g := by
  have : Epi (F.map ((A.π k).app X)) := (SmoothRep.epi_iff_surjective _).mpr
    (Derivative.LevelCalculus.map_surjective_of_exact hF _ (A.surj k X))
  apply (cancel_epi (F.map ((A.π k).app X))).mp
  have he := congrArg F.map (NatTrans.congr_app (A.sum_proj_inc k) X)
  simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app, F.map_sum,
    F.map_comp, F.map_id] at he
  rw [← Category.id_comp (F.map _ ≫ f), ← Category.id_comp (F.map _ ≫ g), ← he,
    Preadditive.sum_comp, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  have hs := h s
  rw [NatTrans.comp_app, F.map_comp, Category.assoc, Category.assoc] at hs
  rw [Category.assoc, hs, Category.assoc]

namespace FaceAction

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]
  {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G}
  (E : Comparison C D) (X : SmoothRep.{0,uG,max uI uG uV} ℂ G)
  {k : ℕ}

/-- The contribution of a single Levi cut to the induced terminal quotient. -/
def generator (s : {s : Finset ι // s.card = k}) :
    (E.sourceTerm.{uI,uG,uV} s.val).obj X ⟶
      E.induce.{uI,uG,uV}.obj ((terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj X)) :=
  E.induce.{uI,uG,uV}.map ((intoTerminal.{uI,uG,uV} C s).app (E.restrict.{uI,uG,uV}.obj X))

section
variable [∀ s, CompactSpace (Induction.LeftQuotient (C.P s))]
  [T2Space G] (hQ : IsClosed (E.Q : Set G))

attribute [local instance] coarseAdditive

include hQ in
theorem generator_ext {Y : SmoothRep.{0,uG,max uI uG uV} ℂ G}
    {f g : E.induce.{uI,uG,uV}.obj ((terminal.{uI,uG,uV} C k).obj
      (E.restrict.{uI,uG,uV}.obj X)) ⟶ Y}
    (h : ∀ s : {s : Finset ι // s.card = k},
      generator.{uI,uG,uV} E X s ≫ f = generator.{uI,uG,uV} E X s ≫ g) :
    f = g :=
  quotient_hom_ext
    (Complex.signedQuotients.{uI,uG,uV} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono)
    E.induce.{uI,uG,uV} (coarse_exact.{uG,max uI uV} E.dec E.closed E.b hQ E.projection)
    (E.restrict.{uI,uG,uV}.obj X) k h

variable [∀ s, CompactSpace (Induction.LeftQuotient (D.P s))]

theorem terminalMap_generator (s : {s : Finset ι // s.card = k})
    (f : (E.sourceTerm.{uI,uG,uV} s.val).obj X) :
    SmoothRep.hom ((E.terminalMap.{uI,uG,uV} hQ k).app X)
      (SmoothRep.hom (generator.{uI,uG,uV} E X s) f) =
    faceSign E.e s.val • SmoothRep.hom ((intoTerminal.{uI,uG,uV} D (faceIndex E.e s)).app X)
      (SmoothRep.hom ((E.component.{uI,uG,uV} s.val).hom.app X) f) :=
  congrArg (fun p => SmoothRep.hom p f) (NatTrans.congr_app (E.into_terminalMap.{uI,uG,uV} hQ s) X)

end

variable {E X} (H : FaceAction E) {Y : SmoothRep.{0,uG,max uI uG uV} ℂ G}
  (T : Transport H.outer.θ X Y)

/-- The signed action on the induced terminal quotient. -/
def induced (k : ℕ) :=
  LeviCompatibility.induce.{uG,max uI uV} H.levi E.dec E.closed
    (Transport.onTerminal.{uI,uG,uV} C H.inner (H.restricted.{uI,uG,uV} T) k)

theorem induced_generator (s t : {s : Finset ι // s.card = k})
    (hst : s.val.map H.inner.a.toEmbedding = t.val) (f : (E.sourceTerm.{uI,uG,uV} s.val).obj X) :
    (H.induced.{uI,uG,uV} T k).lin (SmoothRep.hom (generator.{uI,uG,uV} E X s) f) =
      orientationSign H.inner.a s.val •
        SmoothRep.hom (generator.{uI,uG,uV} E Y t) ((H.staged.{uI,uG,uV} T hst).lin f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact Transport.onTerminal_into.{uI,uG,uV} C H.inner (H.restricted.{uI,uG,uV} T) s t hst
    (coarseEval.{uG,max uI uV} E.dec E.closed E.b
      ((inductionJacquetFunctor.{uG,max uI uV} (C.dec s.val) (C.closed s.val)).obj
        (E.restrict.{uI,uG,uV}.obj X)) f (H.outer.θ.symm g))

private theorem square {V W V' W' : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    (p : V →ₗ[ℂ] W) (q : V' →ₗ[ℂ] W') (u : V →ₗ[ℂ] V') (v : W →ₗ[ℂ] W')
    (x : V) (x' : V') (y : W) (y' : W') {a b c c' d : ℂ}
    (hc : p x = c • y) (hc' : q x' = c' • y') (ha : u x = a • x') (hb : v y = b • y')
    (hd : b * c = d * a * c') : v (p x) = d • q (u x) := by
  rw [hc, map_smul, hb, ha, map_smul, hc', smul_smul, mul_comm c, hd, smul_smul, smul_smul]

variable [∀ s, CompactSpace (Induction.LeftQuotient (C.P s))]
  [∀ s, CompactSpace (Induction.LeftQuotient (D.P s))]
  [T2Space G] (hQ : IsClosed (E.Q : Set G))

/-- The ambient transport through the signed terminal comparison differs
from transport on the source by exactly the exterior determinant. -/
theorem terminalMap_hom (k : ℕ) :
    (E.terminalMap.{uI,uG,uV} hQ k).app X ≫
      (Transport.onTerminal.{uI,uG,uV} D H.outer T
        (Fintype.card κ - Fintype.card ι + k)).hom =
    orientationSign H.outer.a (exteriorRoots E.e) •
      ((H.induced.{uI,uG,uV} T k).hom ≫
        (SmoothRep.pullbackFunctor H.outer.θ).map ((E.terminalMap.{uI,uG,uV} hQ k).app Y)) := by
  apply generator_ext.{uI,uG,uV} E X hQ
  intro s
  apply SmoothRep.hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  let t := permuteCut H.inner.a s
  have hst : s.val.map H.inner.a.toEmbedding = t.val := rfl
  have hb := Transport.onTerminal_into.{uI,uG,uV} D H.outer T (faceIndex E.e s) (faceIndex E.e t)
    (H.face_eq hst) (SmoothRep.hom ((E.component.{uI,uG,uV} s.val).hom.app X) f)
  erw [H.component.{uI,uG,uV} T hst f] at hb
  exact square (SmoothRep.hom ((E.terminalMap.{uI,uG,uV} hQ k).app X)).toLinearMap
    (SmoothRep.hom ((E.terminalMap.{uI,uG,uV} hQ k).app Y)).toLinearMap
    (H.induced.{uI,uG,uV} T k).lin
    (Transport.onTerminal.{uI,uG,uV} D H.outer T (Fintype.card κ - Fintype.card ι + k)).lin
    _ _ _ _ (terminalMap_generator.{uI,uG,uV} E X hQ s f)
    (terminalMap_generator.{uI,uG,uV} E Y hQ t ((H.staged.{uI,uG,uV} T hst).lin f))
    (H.induced_generator.{uI,uG,uV} T s t hst f) hb
    (orientationSign_face E.e H.inner.a H.outer.a H.roots s.val)

theorem terminalMap_apply (k : ℕ)
    (v : E.induce.{uI,uG,uV}.obj ((terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj X))) :
    (Transport.onTerminal.{uI,uG,uV} D H.outer T
        (Fintype.card κ - Fintype.card ι + k)).lin
      (SmoothRep.hom ((E.terminalMap.{uI,uG,uV} hQ k).app X) v) =
    orientationSign H.outer.a (exteriorRoots E.e) •
      SmoothRep.hom ((E.terminalMap.{uI,uG,uV} hQ k).app Y) ((H.induced.{uI,uG,uV} T k).lin v) :=
  congrArg (fun p => SmoothRep.hom p v) (H.terminalMap_hom.{uI,uG,uV} T hQ k)

end FaceAction
end Langlands.Aubert.Twisted
