import Langlands.Ngo.Local.AuxiliaryLoopEvaluation
import Langlands.Ngo.Local.AuxiliaryGroupSequenceProof

/-! # Branch evaluation of the auxiliary embedding -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.Ngo.Cameral Multiplicative Langlands.GroupScheme.Loop

universe u v w

namespace AuxiliaryLoop

open AffineWeil.BaseChange

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] {L : Type w} [Field L] [Algebra (LaurentSeries K) L]

private abbrev laurentTest (K : Type u) [Field K] :
    CommAlgCat.{u} (CommRingCat.of (PowerSeries K)) :=
  CommAlgCat.of _ (LaurentSeries K)

attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option backward.isDefEq.respectTransparency.types false

section

variable {I : Type v} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum I M N} (a : toralInvariants K P →ₐ[K] PowerSeries K)
    (y : LaurentSeries K ⊗[PowerSeries K] cameralAlgebra a →ₐ[LaurentSeries K] L)

private def evaluation : coverRing K P ((arcTest a).obj (laurentTest K)) →+* L := by
  let _ := a.toRingHom.toAlgebra
  let e := tensorEquiv (toralInvariants K P) (toralAlgebra K M) (PowerSeries K) (laurentTest K)
  let d := Algebra.TensorProduct.comm (PowerSeries K) (cameralAlgebra a) (LaurentSeries K)
  exact (y.toRingHom.comp d.toRingHom).comp e.symm.toRingHom

private abbrev tensor (B : Cameral.Test K P) (f : toralAlgebra K M) (z : B) : coverRing K P B :=
  f ⊗ₜ[toralInvariants K P] z

private theorem evaluation_tmul (f : toralAlgebra K M) :
    let A := laurentTest K
    let B := (arcTest a).obj A
    ∀ z : B, evaluation a y (tensor (P := P) B f z) =
      algebraMap (LaurentSeries K) L (show LaurentSeries K from z) *
        y (1 ⊗ₜ[PowerSeries K] cameralFunction a f) := by
  let _ := a.toRingHom.toAlgebra
  let e := tensorEquiv (toralInvariants K P) (toralAlgebra K M) (PowerSeries K) (laurentTest K)
  intro A B z
  have h : e.symm (tensor (P := P) B f z) =
      cameralFunction a f ⊗ₜ[PowerSeries K] (show LaurentSeries K from z) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact ((tensorEquiv_tmul (toralInvariants K P) (toralAlgebra K M)
      (PowerSeries K) (laurentTest K) 1 f z).trans
      (by rw [map_one, one_mul])).symm
  change y (Algebra.TensorProduct.comm (PowerSeries K) (cameralAlgebra a) (LaurentSeries K)
    (e.symm (tensor (P := P) B f z))) = _
  rw [h, Algebra.TensorProduct.comm_tmul]
  have he : (show LaurentSeries K from z) ⊗ₜ[PowerSeries K] cameralFunction a f =
      (show LaurentSeries K from z) •
        ((1 : LaurentSeries K) ⊗ₜ[PowerSeries K] cameralFunction a f) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [he, ← Algebra.smul_def]
  exact y.toLinearMap.map_smul (show LaurentSeries K from z) _

private theorem evaluation_loop
    {J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K P)))}
    (e : affinePointFunctor J.toGrp ≅ rootFunctor K P)
    (b : (loop (arcGroup a J).toGrp).obj (CommAlgCat.of (CommRingCat.of K) K)) (m : M) :
    let x : rootPoints K P ((arcTest a).obj (laurentTest K)) :=
      (arcRootIso (M := J) a e).hom.app (laurentTest K) (loopCoefficients (arcGroup a J).toGrp b)
    (weilGenericEval (cameralAction a) (characterAction P) y
      (weilLoop (arcRootComparison (J := J) a e) b) (ofAdd m) : L) =
      evaluation a y (x.val.val (ofAdd m)) := rfl

end

private theorem loop_map {H G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))} (j : H ⟶ G)
    (b : (loop H).obj (CommAlgCat.of (CommRingCat.of K) K)) :
    loopCoefficients G (targetLoop j b) = loopCoefficients H b ≫ j.hom.hom :=
  (Category.assoc (genericTestIso (K := K)).hom b j.hom.hom).symm

omit [Algebra (LaurentSeries K) L] in
private theorem ext_cover {I : Type v} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum I M N} (B : Cameral.Test K P) (r s : coverRing K P B →+* L)
    (h : ∀ f z, r (tensor B f z) = s (tensor B f z)) (x : coverRing K P B) : r x = s x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (r.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (s.map_add x y).symm)
  | tmul f z => exact h f z

end AuxiliaryLoop

open AuxiliaryLoop

set_option maxHeartbeats 850000 in
/-- The auxiliary sequence evaluates on compatible geometric generic points
by restriction of characters. -/
theorem auxiliaryLoopEvaluation : AuxiliaryLoopEvaluationStatement.{u,v,w} := by
  intro K _ _ D hK α hα a J J₁ _ _ _ _ e e₁ R H G C
  refine (auxiliaryGroupSequence K D hK α hα a J J₁ e e₁).elim fun j hj => ?_
  refine hj.elim fun p hp => ?_
  refine ⟨j, p, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
  let A := laurentTest K
  let B := (arcTest a).obj A
  let B₁ := (arcTest (a.comp α)).obj A
  refine (hp.2.2.2.2.2 A).elim fun c hc => ?_
  intro L _ _ y y₁ hy b
  have h (x : coverRing K (datum D) B₁) : evaluation (a.comp α) y₁ x = evaluation a y (c x) := by
    refine ext_cover B₁ (evaluation (a.comp α) y₁) ((evaluation a y).comp c.toRingHom) ?_ x
    intro f z
    change evaluation (a.comp α) y₁ (tensor B₁ f z) = evaluation a y (c (tensor B₁ f z))
    have ht : c (tensor B₁ f z) = tensor B
        (toralMap K (Endoscopy.ConnectedCentreDatum.restrict D) f) (show B from z) := hc.1 f z
    refine (evaluation_tmul (a.comp α) y₁ f z).trans ?_
    refine (congrArg (fun v => algebraMap (LaurentSeries K) L (show LaurentSeries K from z) * v)
      (hy f)).trans ?_
    exact (evaluation_tmul a y _ (show B from z)).symm.trans (congrArg (evaluation a y) ht.symm)
  apply MonoidHom.ext
  intro m
  apply Units.ext
  dsimp only [MonoidHom.comp_apply]
  refine (evaluation_loop (J := J₁) (a.comp α) y₁ e₁ (targetLoop j b) (toAdd m)).trans ?_
  refine (h _).trans ?_
  let φ (t : affinePoints G A) : coverRing K (datum D) B₁ :=
    let x : rootPoints K (datum D) B₁ := (arcRootIso (M := J₁) (a.comp α) e₁).hom.app A t
    x.val.val m
  refine (congrArg (fun t => evaluation a y (c (φ t))) (loop_map j b)).trans ?_
  refine (congrArg (evaluation a y) (hc.2.1 (loopCoefficients H b) (toAdd m))).trans ?_
  exact (evaluation_loop (J := J) a y e b
    (Endoscopy.ConnectedCentreDatum.restrict D (toAdd m))).symm

end Langlands.Ngo.Local
