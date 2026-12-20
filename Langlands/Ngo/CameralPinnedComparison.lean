import Langlands.Ngo.CameralPinnedPoints
import Langlands.Ngo.CameralPointNaturality

/-! # Equivariance of the split cameral comparison under pinned lifts -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj TensorProduct
universe u v z

namespace Langlands.Ngo.Cameral

section Tests
variable {k : Type u} [Field k] {I : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y} (d : P.Aut)
  {A : Type u} [CommRing A] [Algebra k A] (x : toralAlgebra k X →ₐ[k] A)

private theorem turn_eval_ring (t : coverRing k P (turnTest d (testAt P x))) :
    evaluation P x ((turn_over d (testAt P x)).cover t) =
      evaluation P (x.comp (toralTransport k P d⁻¹)) t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, ha, hb]
  | tmul a b =>
    refine (congrArg (evaluation P x) ((turn_over d (testAt P x)).cover_tmul a b)).trans ?_
    exact (evaluation_tmul P x (toralAlgebraEquiv k d.symm a) b).trans
      (evaluation_tmul P (x.comp (toralTransport k P d⁻¹)) a b).symm

theorem turn_eval (a : fixedPoints k P (turnTest d (testAt P x))) (l : X) :
    Units.map (evaluation P x).toMonoidHom
        (((turn_over d (testAt P x)).points a).val (.ofAdd l)) =
      Units.map (evaluation P (x.comp (toralTransport k P d⁻¹))).toMonoidHom
        (a.val (.ofAdd (d.weightEquiv l))) := by
  have h : d.symm.weightEquiv (d.weightEquiv l) = l := d.weightEquiv.symm_apply_apply l
  exact (congrArg (fun z => Units.map (evaluation P x).toMonoidHom
      (((turn_over d (testAt P x)).points a).val (.ofAdd z))) h.symm).trans
    ((turn_over d (testAt P x)).eval_points _ _ (turn_eval_ring d x) a (d.weightEquiv l))

end Tests

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (d : p.basedRootDatumAut)
  (hε : (toralBaseTransport k p.rootDatum d.val).asIso.hom ≫ ε =
    ε ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom)

local notation "J" => regularCentralizer (adjointAction G) ε
local notation "P₀" => p.rootDatum

variable (j : affinePointFunctor (regularCentralizer (adjointAction G) ε) ⟶ fixed k p.rootDatum)

/-- Apply the pinned lift before comparison and undo the root datum action afterwards. -/
def turnComparison (h : (toralBaseTransport k P₀ d.val).asIso.hom ≫ ε =
    ε ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom) : affinePointFunctor J ⟶ fixed k P₀ where
  app A := GrpCat.ofHom ((turn_over d.val A).points.comp
    ((j.app (turnTest d.val A)).hom.comp (turnPoint d h A)))
  naturality A C f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    refine Eq.trans ?_ ((turn_over d.val A).points_map (turn_over d.val C)
      (turnMap d.val f) f (fun _ => rfl) (j.app _ (turnPoint d h A a)))
    apply congrArg (turn_over d.val C).points
    exact (congrArg (j.app _) (turnPoint_map d h f a)).trans
      (ConcreteCategory.congr_hom (j.naturality (turnMap d.val f)) _)

theorem turnComparison_app {A : Test k P₀} (a : affinePoints J A) :
    (turnComparison d j hε).app A a =
      (turn_over d.val A).points (j.app (turnTest d.val A) (turnPoint d hε A a)) := rfl

section Affine
variable {A : Type u} [CommRing A] [Algebra k A]
  {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}

private theorem toralVector_pinned (ξ : lieKernel p.torus.toGrp A) :
    targetMapLinear (p.basedRootDatumAutLift d).asIso.hom A (toralVector p ξ) =
    toralVector p (targetMap (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.hom) A ξ) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun i => ξ.val ≫ i.hom.hom) (p.basedRootDatumAutLift_square d)).trans
      (Category.assoc _ _ _).symm)

include hε in
private theorem conjugator_pinned {g : Lie.AffinePoints G A} {ξ : lieKernel p.torus.toGrp A}
    (hg : vectorPoints G A (G.adjoint A g (toralVector p ξ)) =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (x.comp (toralInvariants k P₀).val)).op ≫ ε) :
    vectorPoints G A (G.adjoint A (g ≫ (p.basedRootDatumAutLift d).asIso.hom.hom.hom)
      (toralVector p (targetMap (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.hom) A ξ))) =
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
      ((x.comp (toralTransport k P₀ d.val⁻¹)).comp (toralInvariants k P₀).val)).op ≫ ε := by
  rw [← toralVector_pinned, ← SplitExistence.targetMapLinear_adjoint, ← vectorPoints_vectorMap,
    hg, Category.assoc, ← hε, ← Category.assoc, toralBaseTransport_hom, ← Functor.map_comp]
  rfl

private theorem pinned_value (t : Lie.AffinePoints p.torus.toGrp A) (l : characterLattice p.torus) :
    SplitCharacterPoint.value (T := p.torus) (d.val.weightEquiv l) t =
      SplitCharacterPoint.value l (t ≫ (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.inv).hom.hom) := by
  have h : (p.basedRootDatumAutTorusLift d).asIso.inv ≫ l = d.val.weightEquiv l :=
    DFunLike.congr_fun (p.basedRootDatumAutTorusLift_character d) l
  unfold SplitCharacterPoint.value
  rw [← h, comp_groupHom_comp]

private theorem pinned_conjugate (t : Lie.AffinePoints p.torus.toGrp A)
    (g : Lie.AffinePoints G A) :
    (g * ((t ≫ (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.inv).hom.hom) ≫ p.inclusion.hom.hom) * g⁻¹) ≫
      (p.basedRootDatumAutLift d).asIso.hom.hom.hom =
    (g ≫ (p.basedRootDatumAutLift d).asIso.hom.hom.hom) * (t ≫ p.inclusion.hom.hom) * (g ≫ (p.basedRootDatumAutLift d).asIso.hom.hom.hom)⁻¹ := by
  have hi : p.inclusion.hom.hom ≫ (p.basedRootDatumAutLift d).asIso.hom.hom.hom =
      (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.hom).hom.hom ≫ p.inclusion.hom.hom :=
    congrArg (fun f => f.hom.hom) (p.basedRootDatumAutLift_square d)
  have ht : (t ≫ (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.inv).hom.hom) ≫
      (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.hom).hom.hom = t := by
    rw [← comp_groupHom_comp, Iso.inv_hom_id]
    exact Category.comp_id t
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc _ p.inclusion.hom.hom,
    hi, ← Category.assoc _ _ p.inclusion.hom.hom, ht]

end Affine

theorem isComparison_turn (hj : IsComparison p (adjointAction G) ε j) :
    IsComparison p (adjointAction G) ε (turnComparison d j hε) := by
  intro A _ _ x hx ξ hξ g hg a
  let y := x.comp (toralTransport k P₀ d.val⁻¹)
  have hy : IsUnit (y (rootDiscriminant k P₀).val) := by
    change IsUnit (x (invariantTransport k P₀ d.val⁻¹ (rootDiscriminant k P₀)).val)
    rw [invariantTransport_discriminant]
    exact hx
  have hg' := conjugator_pinned d hε (x := x) (g := g) (ξ := ξ) hg
  have h := hj A y hy _ (IsToralTangent.pinned d hξ) _ hg' (turnPoint d hε (testAt P₀ x) a)
  let t := h.choose
  have ht := h.choose_spec.1
  have hval := h.choose_spec.2
  refine ⟨t ≫ (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift d).asIso.inv).hom.hom, ?_, fun l => ?_⟩
  · have he := (underlying_turnPoint d hε (A := testAt P₀ x) a).symm.trans ht
    apply (cancel_mono (p.basedRootDatumAutLift d).asIso.hom.hom.hom.left).mp
    exact he.trans (congrArg Over.Hom.left (pinned_conjugate d t g)).symm
  · refine (congrArg (fun b : fixedPoints k P₀ (testAt P₀ x) =>
        Units.map (evaluation P₀ x).toMonoidHom (b.val (.ofAdd l)))
          (turnComparison_app d hε j (A := testAt P₀ x) a)).trans ?_
    exact (turn_eval d.val x (j.app (turnTest d.val (testAt P₀ x)) (turnPoint d hε _ a)) l).trans
      ((hval (d.val.weightEquiv l)).trans (pinned_value d t l))

/-- Equivariance holds on the entire cameral cover, including the ramification locus. -/
theorem comparison_pinned (hj : IsComparison p (adjointAction G) ε j)
    (hu : ∀ j', IsComparison p (adjointAction G) ε j' → j' = j)
    {A : Test k P₀} (a : affinePoints J A) :
    (turn_over d.val A).points (j.app _ (turnPoint d hε _ a)) = j.app A a :=
  (turnComparison_app d hε j a).symm.trans
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hu (turnComparison d j hε) (isComparison_turn d hε j hj)) A) a)

end Langlands.Ngo.Cameral
