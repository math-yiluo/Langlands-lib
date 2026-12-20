import Langlands.GroupScheme.Loop.SpringerScalars
import Langlands.GroupScheme.Loop.PicardScalars
import Langlands.GroupScheme.Loop.SectionSymmetry

/-! # Change of coefficients for the local Picard action -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u

namespace Langlands.GroupScheme.Loop.DiscScalars

open FppfTorsor ActionStabilizer SpringerDatum

section Square

variable {S T U V W : Scheme.{u}} (J : GroupScheme T) (G : GroupScheme S)
  {a : U ⟶ T} {d : V ⟶ T} {r : U ⟶ S} {s : V ⟶ S} (x : W ⟶ V) (y : W ⟶ U)
  (ha : x ≫ d = y ≫ a) (h : x ≫ s = y ≫ r)

@[reassoc] private theorem map_proj (t : V ⟶ U) {H L : GroupScheme U} (f : H ⟶ L) :
    ((baseChange t).map f).hom.hom.left ≫ pullback.fst L.X.hom t =
      pullback.fst H.X.hom t ≫ f.hom.hom.left := pullback.lift_fst _ _ _

/-- A common projection to the original group gives a commuting square
of the two iterated pullbacks. -/
theorem comparison_square (θ : (baseChange d).obj J ⟶ (baseChange s).obj G)
    (φ : (baseChange a).obj J ⟶ (baseChange r).obj G) (f : J.X.left ⟶ G.X.left)
    (hθ : θ.hom.hom.left ≫ pullback.fst G.X.hom s = pullback.fst J.X.hom d ≫ f)
    (hφ : φ.hom.hom.left ≫ pullback.fst G.X.hom r = pullback.fst J.X.hom a ≫ f) :
    (comparison J d a x y ha).inv ≫ (baseChange x).map θ =
      (baseChange y).map φ ≫ (comparison G s r x y h).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · rw [Grp.comp_hom_hom, Grp.comp_hom_hom, Over.comp_left, Over.comp_left,
        Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        comparison_fst, map_proj_assoc, map_proj_assoc, hθ, hφ, comparison_fst_assoc]
    · rw [Category.assoc, Category.assoc,
        show pullback.snd G.X.hom r = ((baseChange r).obj G).X.hom from rfl,
        pullback.condition]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ y) ((Over.w _).trans (Over.w _).symm)
  · exact (Over.w _).trans (Over.w _).symm

end Square

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
local notation "res" => AffineWeil.restrictScalars k K
variable {S : Scheme.{u}} {G : GroupScheme S}
  {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S}
  {s : Spec (CommRingCat.of (PowerSeries K)) ⟶ S}
  (h : coeff k K ≫ r = s) (A : CommAlgCat.{u} (CommRingCat.of K))

section Stable

variable {T : Scheme.{u}} {J : GroupScheme T}
  {a : Spec (CommRingCat.of (PowerSeries k)) ⟶ T}
  {d : Spec (CommRingCat.of (PowerSeries K)) ⟶ T}
  (ha : coeff k K ≫ a = d)
  {θ : (baseChange d).obj J ⟶ (baseChange s).obj G}
  {φ : (baseChange a).obj J ⟶ (baseChange r).obj G}
  [IsAffineHom ((baseChange d).obj J).X.hom] [IsAffineHom ((baseChange a).obj J).X.hom]
  [Flat ((baseChange d).obj J).X.hom] [Flat ((baseChange a).obj J).X.hom]
  [IsAffineHom ((baseChange s).obj G).X.hom] [IsAffineHom ((baseChange r).obj G).X.hom]

/-- Equivariance of the comparison on stable subsets, tested on classes. -/
theorem equiv_act (w : (groupIso J ha A).inv ≫ (baseChange (discSpec A).hom).map θ =
    (baseChange (discSpec ((res).obj A)).hom).map φ ≫ (groupIso G h A).inv)
    {X : Set (Grassmannian (k := CommRingCat.of K) ((baseChange s).obj G) A)}
    {Y : Set (Grassmannian (k := CommRingCat.of k) ((baseChange r).obj G) ((res).obj A))}
    (hx : Picard.Stable θ X) (hy : Picard.Stable φ Y)
    (p : Grassmannian (k := CommRingCat.of K) ((baseChange d).obj J) A)
    (z : X) (z' : Y) (hz' : z'.val = equiv G h A z.val) :
    equiv G h A (Picard.act twistedTorsorStatement hx p z).val =
      (Picard.act twistedTorsorStatement hy (equiv J ha A p) z').val := by
  obtain ⟨p⟩ := p
  let t := z.val.out
  have ht : z.val = Quotient.mk _ t := (Quotient.out_eq _).symm
  obtain ⟨u, -⟩ := hx t (ht ▸ z.property)
  obtain ⟨D⟩ := u.exists_twist twistedTorsorStatement p
  have ht' : z'.val = Quotient.mk _ (framed G h A t) := hz'.trans (congrArg (equiv G h A) ht)
  refine (congrArg (equiv G h A) (Picard.act_val twistedTorsorStatement hx p t z ht u D)).trans ?_
  exact (Picard.act_val twistedTorsorStatement hy (framed J ha A p) (framed G h A t) z' ht'
    (integral ha A h w u) (changeTwist ha A h w u p D)).symm

end Stable

variable {V C : Over S} {b : SchemeAction G V} {χ : V ⟶ C} {ε : C ⟶ V} {U : V.left.Opens}
  (q : SectionSymmetry b χ ε U) (ho : Set.range (sectionOrbit b ε).left ⊆ U)

section Projection

variable {R : CommRingCat.{u}} {t : Spec (CommRingCat.of (PowerSeries R)) ⟶ S}
  (v : Over.mk t ⟶ C)

include ho in
private theorem family_proj :
    (q.family v).hom.hom.hom.left ≫ pullback.fst G.X.hom t =
      pullback.fst (fibreGroup b ε).X.hom v.left ≫
        (fibreInclusion b ε).hom.hom.left ≫ pullback.fst G.X.hom C.hom := by
  have e : (q.family v).hom = _ :=
    comparison_hom b χ ε q.invariant q.section_comp q.hom q.equivariant v U q.extension ho
  rw [e, Grp.comp_hom_hom, Over.comp_left, Category.assoc,
    Descent.pullbackComparison_hom_fst C.hom v.left t v.w G, map_proj_assoc]

include q in
private theorem properties :
    IsCommMonObj ((baseChange v.left).obj (fibreGroup b ε)).X ∧
    IsAffineHom ((baseChange v.left).obj (fibreGroup b ε)).X.hom ∧
    Smooth ((baseChange v.left).obj (fibreGroup b ε)).X.hom ∧
    IsAffineHom ((baseChange t).obj G).X.hom ∧
    IsSeparated (specialize b t (v ≫ ε) U).V.hom ∧
    IsSeparated ((Over.pullback t).obj C).hom := by
  have := q.comm
  have := q.smooth
  have := q.separated
  have := q.separatedBase
  refine ⟨?_, MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ q.affine, ?_,
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ q.affineGroup, ?_, ?_⟩
  · change IsCommMonObj ((Over.pullback v.left).obj (fibreGroup b ε).X)
    infer_instance
  · change Smooth (pullback.snd (fibreGroup b ε).X.hom v.left)
    infer_instance
  · change IsSeparated (pullback.snd V.hom t)
    infer_instance
  · change IsSeparated (pullback.snd C.hom t)
    infer_instance

end Projection

variable {a : Over.mk r ⟶ C} {d : Over.mk s ⟶ C} (ha : coeff k K ≫ a.left = d.left)

/-- The coefficient comparisons for the section stabilizer and the Springer
fibre intertwine the two twisting actions. -/
def actionIso (ho : Set.range (sectionOrbit b ε).left ⊆ U) :
    Picard.ActionIso (q.action (k := CommRingCat.of K) d)
      ((q.action (k := CommRingCat.of k) a).whisker res) := by
  obtain ⟨ca, ia, sa, ga, va, ba⟩ := properties (R := CommRingCat.of k) q a
  obtain ⟨cd, id', sd, gd, vd, bd⟩ := properties (R := CommRingCat.of K) q d
  have he : coeff k K ≫ (a ≫ ε).left = (d ≫ ε).left :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ε.left) ha)
  let e := springerIso b h he U
  refine ⟨picardIso (fibreGroup b ε) ha, e, ?_⟩
  intro A p z
  have w := comparison_square (fibreGroup b ε) G (discSpec A).hom
    (discSpec ((res).obj A)).hom (disc_comp ha A) (disc_comp h A)
    (q.family (k := CommRingCat.of K) d).hom (q.family (k := CommRingCat.of k) a).hom
    ((fibreInclusion b ε).hom.hom.left ≫ pullback.fst G.X.hom C.hom)
    (family_proj (R := CommRingCat.of K) q ho d) (family_proj (R := CommRingCat.of k) q ho a)
  let F := q.family (k := CommRingCat.of K) d
  let H := q.family (k := CommRingCat.of k) a
  apply Subtype.ext
  exact equiv_act h A ha w (stable F.hom_fixes F.hom_extends Set.univ A)
    (stable H.hom_fixes H.hom_extends Set.univ ((res).obj A)) p z (e.hom.app A z) rfl

end Langlands.GroupScheme.Loop.DiscScalars
