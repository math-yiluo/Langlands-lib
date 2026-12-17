import Langlands.Ngo.Nonstandard.PairedWeylTwist
import Langlands.Ngo.EtaleTwistMapProof
import Langlands.GroupScheme.SemidirectProduct

/-! # Descent of an equivariant relabelling of Weyl groups -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

attribute [local instance] finite_weylGroup

namespace WeylDescent

open ConstantFinite

variable {S : Scheme.{u}} {T Z : Over S} {D : Type v} [Group D]
  {G H : Type*} [Finite G] [Finite H]

open Limits in
/-- Test equality on the inverse images of all summands of the constant scheme. -/
private theorem onLabels_ext (x : T ⟶ space S G) {p q : T ⟶ Z}
    (h : ∀ {U : Over S} (g : U ⟶ T) (w : G), g ≫ x = point U w → g ≫ p = g ≫ q) :
    p = q := by
  let j := sectionHom S (G := G)
  have c : Nonempty (IsColimit (Cofan.mk T.left fun w => pullback.fst x.left (j w))) := by
    refine ((FinitaryExtensive.isVanKampen_finiteCoproducts (sectionsColimit S G))
      _ (Discrete.natTrans fun w => pullback.snd x.left (j w.as)) x.left ?_
      (NatTrans.Equifibered.of_discrete _)).mpr ?_
    · ext w
      simp [j, pullback.condition]
    · intro w
      exact IsPullback.of_hasPullback x.left (j w.as)
  apply Over.OverMorphism.ext
  apply Cofan.IsColimit.hom_ext c.some
  intro w
  let U := Over.mk (pullback.fst x.left (j w) ≫ T.hom)
  let g : U ⟶ T := Over.homMk (pullback.fst x.left (j w)) rfl
  have hx : g.left ≫ x.left = pullback.snd x.left (j w) ≫ j w := pullback.condition
  have hs : pullback.snd x.left (j w) = U.hom := by
    have hw := Over.w (g ≫ x)
    change (g.left ≫ x.left) ≫ (space S G).hom = U.hom at hw
    rwa [hx, Category.assoc, sectionHom_hom, Category.comp_id] at hw
  rw [hs] at hx
  exact congrArg CommaMorphism.left (h g w (Over.OverMorphism.ext hx))

open CartesianMonoidalCategory in
/-- Map each summand to the summand with its new label. -/
private def relabel (S : Scheme.{u}) (e : G → H) : space S G ⟶ space S H :=
  lift (𝟙 _) (toUnit _) ≫ extend (fun w => point (𝟙_ (Over S)) (e w))

open CartesianMonoidalCategory in
@[reassoc]
private lemma point_relabel (T : Over S) (e : G → H) (w : G) :
    point T w ≫ relabel S e = point T (e w) := by
  rw [relabel, ← Category.assoc, comp_lift, Category.comp_id, lift_point_extend, comp_point]

variable [Group G] [Group H]

private def relabelIso (S : Scheme.{u}) (e : G ≃* H) : space S G ≅ space S H where
  hom := relabel S e
  inv := relabel S e.symm
  hom_inv_id := by
    apply point_ext
    intro w
    rw [point_relabel_assoc, point_relabel, MulEquiv.symm_apply_apply, Category.comp_id]
  inv_hom_id := by
    apply point_ext
    intro w
    rw [point_relabel_assoc, point_relabel, MulEquiv.apply_symm_apply, Category.comp_id]

private def labelAction (S : Scheme.{u}) (r : D →* MulAut G) : D →* Aut (space S G) :=
  MonoidHom.mk' (fun d => Aut.of (relabelIso S (r d))) (by
    intro d t
    apply Aut.ext
    apply Iso.ext
    change relabel S (r (d * t)) = relabel S (r t) ≫ relabel S (r d)
    apply point_ext
    intro w
    rw [point_relabel, point_relabel_assoc, point_relabel, map_mul]
    rfl)

variable {A : BasedDatum.{i,u,y}} {R : Type u} [CommRing R]
  {f : S ⟶ Spec (CommRingCat.of R)} {ρ : EtaleRightTorsor S D}
  {a : D →* A.datum.Aut} {M : ToralTwist f ρ a} (W : M.Weyl)

/-- View the twisted group as a twist of a constant scheme with any equivariantly
identified set of group labels. -/
private def withLabels (r : D →* MulAut G) (e : G ≃* A.datum.weylGroup)
    (he : ∀ d w, e (r d w) = weylAction a d (e w)) : TwistedSpace ρ (labelAction S r) where
  bundle := W.group.X
  chart {T} s := Equiv.trans
    { toFun := fun x => x ≫ (relabelIso S e).hom
      invFun := fun y => y ≫ (relabelIso S e).inv
      left_inv := by intro x; simp
      right_inv := by intro y; simp }
    (W.chart s).toEquiv
  naturality g s x := by
    change W.chart _ ((g ≫ x) ≫ relabel S e) = g ≫ W.chart s (x ≫ relabel S e)
    rw [W.naturality, Category.assoc]
  changeFrame {T} s d x := by
    change W.chart _ (x ≫ relabel S e) = W.chart s ((x ≫ relabel S (r d)) ≫ relabel S e)
    apply onLabels_ext x
    intro U g w hw
    rw [W.naturality, W.naturality, ρ.restrict_act, ← Category.assoc, hw, point_relabel,
      ← Category.assoc, ← Category.assoc, hw, point_relabel, point_relabel, he]
    exact W.changeFrame _ _ _

/-- Maps out of the twisted group are determined on all framed labels. -/
private theorem framed_ext {p q : W.group.X ⟶ Z}
    (h : ∀ {T : Over S} (s : ρ.F.obj (op T)) (w : A.datum.weylGroup),
      W.chart s (point T w) ≫ p = W.chart s (point T w) ≫ q) : p = q := by
  apply ρ.hom_ext
  intro T x s
  obtain ⟨u, rfl⟩ := (W.chart s).surjective x
  apply onLabels_ext u
  intro U g w hw
  rw [← Category.assoc, ← Category.assoc, W.naturality, hw, h]

variable {B : BasedDatum.{j,u,z}} {b : D →* B.datum.Aut} {N : ToralTwist f ρ b}
  (V : N.Weyl) (e : A.datum.weylGroup ≃* B.datum.weylGroup)

/-- The product can be checked on two labels in the same frame. -/
private theorem multiplicative (p : W.group.X ⟶ V.group.X)
    (h : ∀ {T : Over S} (s : ρ.F.obj (op T)) (w : A.datum.weylGroup),
      W.chart s (point T w) ≫ p = V.chart s (point T (e w))) : IsMonHom p := by
  apply Semidirect.isMonHom_of_mul_comp
  intro T x y
  apply ρ.hom_ext
  intro U g s
  rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc]
  obtain ⟨u, hu⟩ := (W.chart s).surjective (g ≫ x)
  obtain ⟨v, hv⟩ := (W.chart s).surjective (g ≫ y)
  rw [← hu, ← hv]
  apply onLabels_ext u
  intro L i w hw
  rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
    W.naturality, W.naturality, hw]
  -- The first label stays constant on every further restriction.
  apply onLabels_ext (i ≫ v)
  intro K j t ht
  rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
    W.naturality, W.naturality, comp_point, ht, ← map_mul, point_mul, h, h, h,
    ← map_mul, point_mul, map_mul]

end WeylDescent

open WeylDescent ConstantFinite in
/-- The equivariant Weyl equivalence descends uniquely, with its prescribed
value in every frame of the common torsor. -/
theorem weylTwistIso {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (e : A.datum.weylGroup ≃* B.datum.weylGroup) {R : Type u} [CommRing R] {S : Scheme.{u}}
    {f : S ⟶ Spec (CommRingCat.of R)} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
    {a : D →* A.datum.Aut} {b : D →* B.datum.Aut} {M : ToralTwist f ρ a} {N : ToralTwist f ρ b}
    (W : M.Weyl) (V : N.Weyl) : WeylTwistIsoStatement (A := A) (B := B) e W V := by
  intro he
  let L := withLabels (A := A) W (weylAction a) (MulEquiv.refl _) (fun _ _ => rfl)
  let K := withLabels (A := B) V (weylAction a) e
    (fun d w => DFunLike.congr_fun (he d) w)
  let p : W.group.X ≅ V.group.X := TwistedSpace.comparison twistMap L K
  have hp {T : Over S} (s : ρ.F.obj (op T)) (w : A.datum.weylGroup) :
      W.chart s (point T w) ≫ p.hom = V.chart s (point T (e w)) := by
    have h := TwistedSpace.comparison_apply twistMap L K s (point T w)
    change W.chart s (point T w ≫ relabel S (MulEquiv.refl _)) ≫ p.hom =
      V.chart s (point T w ≫ relabel S e) at h
    rw [point_relabel, point_relabel] at h
    exact h
  have : IsMonHom p.hom := multiplicative (A := A) (B := B) W V e p.hom hp
  refine ⟨Grp.mkIso' p, fun s w => hp s w, ?_⟩
  intro q hq
  apply Iso.ext
  apply Grp.hom_ext
  apply framed_ext (A := A) W
  intro T s w
  exact (hq s w).trans (hp s w).symm

end Langlands.Ngo.Nonstandard
