import Langlands.Ngo.Counting.LoopProjection

/-! # Compatibility of the two changes of integral model with loop projection -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting
universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of (LaurentSeries K)))}

/-- The underlying scheme point is obtained by forgetting the generic base
coordinate after applying the inverse of the generic identification. -/
theorem rationalLoopEquiv_left (B : IntegralModel (PowerSeries K) (LaurentSeries K) G)
    (g : rationalPoints G) :
    (rationalLoopEquiv B g).left = g.left ≫ B.genericIso.inv.hom.hom.left ≫
      pullback.fst B.group.X.hom (Spec.algebraMap (PowerSeries K) (LaurentSeries K)) := by
  change 𝟙 _ ≫ (baseChangeBasePointsEquiv (Spec.algebraMap (PowerSeries K) (LaurentSeries K))
    B.group (rationalPoints.map B.genericIso.inv g)).left = _
  rw [Category.id_comp, baseChangeBasePointsEquiv_left, rationalPoints.map_apply, Over.comp_left,
    Category.assoc]

private lemma loop_fst {A : Type u} [CommRing A] [IsDomain A]
    [Algebra A (LaurentSeries K)] [IsFractionRing A (LaurentSeries K)]
    (M : IntegralModel A (LaurentSeries K) G)
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of A))
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b = Spec.algebraMap A (LaurentSeries K))
    (g : rationalPoints G) :
    (rationalLoopEquiv (M.baseChangeModel b hb) g).left ≫ pullback.fst M.group.X.hom b =
      g.left ≫ M.genericIso.inv.hom.hom.left ≫
        pullback.fst M.group.X.hom (Spec.algebraMap A (LaurentSeries K)) := by
  rw [rationalLoopEquiv_left]
  let q := Spec.algebraMap (PowerSeries K) (LaurentSeries K)
  let r := Spec.algebraMap A (LaurentSeries K)
  change (g.left ≫ (M.genericIso.inv.hom.hom.left ≫
    (Descent.pullbackComparison b q r hb M.group).inv.hom.hom.left) ≫
      pullback.fst ((baseChange b).obj M.group).X.hom q) ≫ _ = _
  rw [Category.assoc, Category.assoc, Category.assoc, Descent.pullbackComparison_inv_fst]

end

set_option maxHeartbeats 2000000 in
/-- The loop projection is the coefficient point in the original generic
fibre, and conjugation on this point is pullback by the coefficient map. -/
theorem loopProjection : LoopProjectionStatement.{u} := by
  intro R F A K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G N b hb E B p project
  have h (g) : project g = (baseChangeCoeffEquiv F E G g).left ≫ N.genericIso.inv.hom.hom.left ≫
      pullback.fst N.group.X.hom (Spec.algebraMap R F) := by
    have hc := N.baseChangeGenericIso_hom_fst A E
    have hi : (N.baseChangeGenericIso A E).inv.hom.hom.left ≫
        (N.baseChangeGenericIso A E).hom.hom.hom.left = 𝟙 _ :=
      congrArg (fun f => f.hom.hom.left) (N.baseChangeGenericIso A E).inv_hom_id
    dsimp only [project, p, B]
    rw [← Category.assoc, loop_fst, baseChangeCoeffEquiv_left]
    simp only [Category.assoc]
    change g.left ≫ (N.baseChangeGenericIso A E).inv.hom.hom.left ≫
      pullback.fst (pullback.snd N.group.X.hom (Spec.algebraMap R A)) (Spec.algebraMap A E) ≫
      pullback.fst N.group.X.hom (Spec.algebraMap R A) = _
    rw [← hc]
    rw [← Category.assoc (N.baseChangeGenericIso A E).inv.hom.hom.left, hi, Category.id_comp]
  refine ⟨h, ?_⟩
  intro τ g
  have hc : (baseChangeCoeffEquiv F E G (rationalConjugate F E G τ g)).left =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ (baseChangeCoeffEquiv F E G g).left :=
    congrArg (fun p => p.left) (baseChangeCoeffEquiv_rationalConjugate F E G τ g)
  rw [h, h, hc, Category.assoc]

end Langlands.Ngo.Counting
