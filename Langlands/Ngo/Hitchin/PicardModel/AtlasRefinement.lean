import Langlands.Ngo.Hitchin.ReductionAtlas
import Langlands.Ngo.Hitchin.StackFamilyAtlas

/-! # Refining a family atlas to carry a reduction of structure group -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.Stacks
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} {F : Presheaf B} {U T V : Over B}

private lemma restrict_comp (a : V ⟶ U) (b : U ⟶ T) (η : F.obj (op T)) :
    F.map (a ≫ b).op η = F.map a.op (F.map b.op η) := by
  rw [op_comp, F.map_comp, types_comp_apply]

/-- Refine the scheme of an overlap by base change on the chart side. -/
def FamilyOverlap.refine {ξ : F.obj (op U)} {η : F.obj (op T)}
    (D : FamilyOverlap ξ η) (v : V ⟶ U) [Smooth v.left] [Surjective v.left] :
    FamilyOverlap (F.map v.op ξ) η := by
  let W : Over B := Over.mk (pullback.fst D.chart.left v.left ≫ D.scheme.hom)
  let p : W ⟶ D.scheme := Over.homMk (pullback.fst D.chart.left v.left) rfl
  let q : W ⟶ V := Over.homMk (pullback.snd D.chart.left v.left) (by
    change _ = pullback.fst D.chart.left v.left ≫ D.scheme.hom
    rw [← Over.w D.chart, ← Category.assoc, pullback.condition, Category.assoc, Over.w])
  have e : p ≫ D.chart = q ≫ v := by
    ext1
    exact pullback.condition
  refine ⟨W, q, p ≫ D.test, ?_, ?_, ?_, ?_⟩
  · change Smooth (pullback.fst D.chart.left v.left ≫ D.test.left)
    infer_instance
  · change Surjective (pullback.fst D.chart.left v.left ≫ D.test.left)
    infer_instance
  · rw [← restrict_comp, ← e, restrict_comp, D.eq, restrict_comp]
  · intro Z a b hab
    obtain ⟨i, hi, hi'⟩ := D.lift (a ≫ v) b (by rw [restrict_comp, hab])
    have he : i.left ≫ D.chart.left = a.left ≫ v.left :=
      congrArg (fun f => f.left) hi
    let j : Z ⟶ W := Over.homMk (pullback.lift i.left a.left he) (by
      change _ ≫ pullback.fst D.chart.left v.left ≫ D.scheme.hom = _
      rw [pullback.lift_fst_assoc, Over.w])
    have hj : j ≫ p = i := by
      ext1
      exact pullback.lift_fst _ _ _
    refine ⟨j, ?_, by rw [← Category.assoc, hj, hi']⟩
    ext1
    exact pullback.lift_snd _ _ _

/-- Smooth surjective changes of chart preserve family atlases. -/
def FamilyAtlas.refine (A : FamilyAtlas F) (v : V ⟶ A.chart)
    [Smooth v.left] [Surjective v.left] : FamilyAtlas F where
  chart := V
  obj := F.map v.op A.obj
  cover η := (A.cover η).refine v

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {J K : CommGroupScheme X.left} {i : J ⟶ K}

/-- Given a chart on isomorphism classes, lift a representative of that chart
after a smooth surjective change of parameters. -/
theorem ReductionAtlas.of_family_lifts
    (A : FamilyAtlas (picardIsoClasses X K)) (hA : LocallyOfFiniteType A.chart.hom)
    (lifts : ∀ (S : Over (Spec (.of k))), LocallyOfFiniteType S.hom →
      ∀ Q : Bun X K.toGrp S, ∃ (V : Over (Spec (.of k))) (v : V ⟶ S),
      Smooth v.left ∧ Surjective v.left ∧ ∃ P : Bun X J.toGrp V,
        Nonempty (Along ((GroupScheme.baseChange (family X V).hom).map
          (CommGroupScheme.groupHom i)) P ((Bun.restrict X K.toGrp v).obj Q))) :
    Nonempty (ReductionAtlas X i) := by
  obtain ⟨Q, hQ⟩ := Quotient.exists_rep A.obj
  let E := bunStackEquivalence X K.toGrp A.chart
  have he : A.obj = classOf (F := bunStack X K.toGrp)
      (E.functor.obj (E.inverse.obj Q)) :=
    hQ.symm.trans (Quotient.sound ⟨(E.counitIso.app Q).symm⟩)
  obtain ⟨V, v, hs, hp, P, ⟨a⟩⟩ := lifts A.chart hA (E.inverse.obj Q)
  refine ⟨A.refine v, ?_, P, (Bun.restrict X K.toGrp v).obj (E.inverse.obj Q), a, ?_⟩
  · change LocallyOfFiniteType V.hom
    rw [← Over.w v]
    infer_instance
  · change (isoClasses (bunStack X K.toGrp)).map v.op A.obj = _
    rw [he]
    rfl

/-- The same criterion applies to a smooth scheme atlas of the target stack. -/
theorem ReductionAtlas.of_local_lifts (h : HasLocallyFiniteTypeSmoothSchemeAtlas
    (bunStack X K.toGrp))
    (lifts : ∀ (S : Over (Spec (.of k))), LocallyOfFiniteType S.hom →
      ∀ Q : Bun X K.toGrp S, ∃ (V : Over (Spec (.of k))) (v : V ⟶ S),
      Smooth v.left ∧ Surjective v.left ∧ ∃ P : Bun X J.toGrp V,
        Nonempty (Along ((GroupScheme.baseChange (family X V).hom).map
          (CommGroupScheme.groupHom i)) P ((Bun.restrict X K.toGrp v).obj Q))) :
    Nonempty (ReductionAtlas X i) := by
  obtain ⟨A, hA⟩ := exists_familyAtlas h
  exact of_family_lifts A hA lifts

end Langlands.Ngo.Hitchin
