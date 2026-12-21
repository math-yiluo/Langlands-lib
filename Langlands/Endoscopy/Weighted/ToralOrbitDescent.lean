import Langlands.Endoscopy.Weighted.ToralOrbitZariski
import Langlands.Endoscopy.SimultaneousTransfer.GeometricClassClosedReduction
import Langlands.GroupScheme.Lie.RelativeVectorBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange

/-! # Descent of the geometric orbit of a toral point -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.TorusFixedOrbit

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {X : Over (Spec (CommRingCat.of F))}

local notation "Pk" => Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F))))

local notation "bm" => toAlgebraicClosure F

/-- The rational points `w` of `X` such that `w = g • y` for some point `g` of `G` with values
in an algebraic closure of `F`. -/
def geometricOrbit (a : SchemeAction G X) (y : RationalPoint F X) : Set (RationalPoint F X) :=
  {w | ∃ g : ringTest F (AlgebraicClosure F) ⟶ G.X,
    toUnit (ringTest F (AlgebraicClosure F)) ≫ w =
      a.act g (toUnit (ringTest F (AlgebraicClosure F)) ≫ y)}

/-- The `F`-scheme `Spec F̄` as the image of the identity test over `F̄`. -/
def closureTestIso :
    (Over.map (toAlgebraicClosure F)).obj (Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F))))) ≅
      ringTest F (AlgebraicClosure F) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ Spec.algebraMap F (AlgebraicClosure F) = 𝟙 _ ≫ toAlgebraicClosure F
    rfl)

/-- The scalar extension to `F̄` of a rational point of `X`, as a rational point of the base
change of `X`. -/
def closureExtend (y : RationalPoint F X) :
    Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F)))) ⟶
      (Over.pullback (toAlgebraicClosure F)).obj X :=
  (Over.mapPullbackAdj (toAlgebraicClosure F)).homEquiv _ X (toUnit _ ≫ y)

theorem closureExtend_fst (y : RationalPoint F X) :
    (closureExtend y).left ≫ pullback.fst X.hom (toAlgebraicClosure F) =
      toAlgebraicClosure F ≫ y.left := by
  have h : (toUnit ((Over.map (toAlgebraicClosure F)).obj
      (Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F))))))).left =
        toAlgebraicClosure F := by
    simp
  have h2 := congrArg CommaMorphism.left
    (((Over.mapPullbackAdj (toAlgebraicClosure F)).homEquiv Pk X).symm_apply_apply
      (toUnit _ ≫ y))
  rw [Comma.comp_left] at h2
  refine Eq.trans ?_ (h2.trans (congrArg (· ≫ y.left) h))
  rfl

/-- Over the base change of `X` to `F̄`, the only point lying over the underlying point of a
rational point `y` of `X` is the underlying point of its scalar extension. -/
theorem eq_closureExtend_of_fst_eq (y : RationalPoint F X) (z : ↥(pullback X.hom bm))
    (hz : pullback.fst X.hom bm z = y.left (IsLocalRing.closedPoint F)) :
    z = (closureExtend y).left (IsLocalRing.closedPoint (AlgebraicClosure F)) := by
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := y.left) (g := pullback.fst X.hom bm) (IsLocalRing.closedPoint F) z hz.symm
  have hcomm : bm ≫ y.left = (closureExtend y).left ≫ pullback.fst X.hom bm :=
    (closureExtend_fst y).symm
  have hy : y.left ≫ X.hom = 𝟙 _ := Over.w y
  have : IsIso (y.left ≫ X.hom) := by rw [hy]; infer_instance
  let q := (pullbackRightPullbackFstIso X.hom bm y.left).hom ≫
    pullback.snd (y.left ≫ X.hom) bm
  have : Subsingleton ↥(pullback y.left (pullback.fst X.hom bm)) :=
    q.homeomorph.injective.subsingleton
  rw [← hw, Subsingleton.elim w
    (pullback.lift _ _ hcomm (IsLocalRing.closedPoint (AlgebraicClosure F)))]
  exact congrArg (fun f : Spec (CommRingCat.of (AlgebraicClosure F)) ⟶ _ =>
    f (IsLocalRing.closedPoint (AlgebraicClosure F))) (pullback.lift_snd _ _ hcomm)

/-- Membership in the geometric orbit, read on the base change of the action to `F̄`. -/
theorem mem_geometricOrbit_iff (a : SchemeAction G X) (y w : RationalPoint F X) :
    w ∈ geometricOrbit a y ↔ ∃ g : Pk ⟶ ((GroupScheme.baseChange bm).obj G).X,
      closureExtend w = (Lie.pullAction bm a).act g (closureExtend y) := by
  let A := (Over.mapPullbackAdj bm).homEquiv Pk X
  let e := closureTestIso (F := F)
  have hsymm : ∀ u : RationalPoint F X, A.symm (closureExtend u) = toUnit _ ≫ u :=
    fun u => A.symm_apply_apply _
  have hunit : toUnit ((Over.map bm).obj Pk) =
      e.hom ≫ toUnit (ringTest F (AlgebraicClosure F)) :=
    toUnit_unique _ _
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(GroupScheme.baseChangePointsEquiv bm G Pk).symm (e.hom ≫ g), ?_⟩
    apply A.symm.injective
    rw [Lie.pullAction_apply, MulEquiv.apply_symm_apply, hsymm, hsymm, hunit, Category.assoc, hg,
      SchemeAction.naturality, Category.assoc]
  · rintro ⟨g', hg'⟩
    refine ⟨e.inv ≫ GroupScheme.baseChangePointsEquiv bm G Pk g', ?_⟩
    have h := congrArg A.symm hg'
    rw [Lie.pullAction_apply, hsymm, hsymm, hunit] at h
    have h2 := congrArg (e.inv ≫ ·) h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, SchemeAction.naturality] at h2
    exact h2

/-- Let `G` be a connected reductive group over a field `F` acting on an affine scheme `X` of
finite type, and let `v` be a rational point of `X` fixed by every point of a maximal torus of
`G`. Then the rational points of `X` in the orbit of `v` under the points of `G` with values in
an algebraic closure of `F` form a closed set for the canonical topology on rational points. -/
theorem isClosed_geometricOrbit [TopologicalSpace F] [T1Space F] (hG : IsConnectedReductive G)
    [IsAffine X.left] [LocallyOfFiniteType X.hom]
    (a : SchemeAction G X) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : T.toGrp ⟶ G} (hj : IsMaximalTorus j) (v : RationalPoint F X)
    (hv : ∀ (Z : Over (Spec (CommRingCat.of F))) (t : Z ⟶ T.X),
      a.act (t ≫ j.hom.hom) (toUnit Z ≫ v) = toUnit Z ≫ v) :
    @IsClosed (RationalPoint F X) (rationalPointTopology F X) (geometricOrbit a v) := by
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have hG' := hG.baseChange_toAlgebraicClosure
  have : Smooth ((GroupScheme.baseChange bm).obj G).X.hom := hG'.smooth
  have : IsAffineHom ((GroupScheme.baseChange bm).obj G).X.hom := hG'.isAffineHom
  have : ConnectedSpace ((GroupScheme.baseChange bm).obj G).X.left := hG'.connectedSpace
  have : IsAffine ((Over.pullback bm).obj X).left := inferInstanceAs (IsAffine (pullback X.hom bm))
  have : LocallyOfFiniteType ((Over.pullback bm).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom bm))
  have hj' := (maximalTorusBaseChange F (AlgebraicClosure F) G T j hj.1 hj.2.1).1 hj
  obtain ⟨Z, hZ, hZv⟩ := exists_isClosed_orbit_of_torus (Lie.pullAction bm a) hj'
    (closureExtend v) (by
      intro t
      apply ((Over.mapPullbackAdj bm).homEquiv Pk X).symm.injective
      have h1 : GroupScheme.baseChangePointsEquiv bm G Pk
          (t ≫ ((GroupScheme.baseChange bm).map j).hom.hom) =
            ((Over.mapPullbackAdj bm).homEquiv Pk T.X).symm t ≫ j.hom.hom :=
        (Over.mapPullbackAdj bm).homEquiv_naturality_right_symm t j.hom.hom
      have h2 : ((Over.mapPullbackAdj bm).homEquiv Pk X).symm (closureExtend v) =
          toUnit _ ≫ v :=
        Equiv.symm_apply_apply _ _
      rw [Lie.pullAction_apply, h1, h2, hv])
  have hclosed : IsClosedMap (pullback.fst X.hom bm) := by
    have : IsIntegralHom bm :=
      IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
    exact Scheme.Hom.isClosedMap _
  have key : geometricOrbit a v =
      {y | y.left (IsLocalRing.closedPoint F) ∈ pullback.fst X.hom bm '' Z} := by
    ext w
    rw [mem_geometricOrbit_iff]
    rw [← hZv (closureExtend w)]
    constructor
    · intro hw
      refine ⟨_, hw, ?_⟩
      refine (congrArg (fun f => f (IsLocalRing.closedPoint (AlgebraicClosure F)))
        (closureExtend_fst w)).trans ?_
      exact (Scheme.Hom.comp_apply _ _ _).trans
        (congrArg w.left (Subsingleton.elim (α := ↥(Spec (CommRingCat.of F))) _ _))
    · rintro ⟨z, hz, hzw⟩
      rwa [← eq_closureExtend_of_fst_eq w z hzw]
  rw [key]
  exact SimultaneousTransfer.isClosed_setOf_rationalPoint_mem F X _ (hclosed Z hZ)

end Langlands.Endoscopy.Weighted.TorusFixedOrbit
