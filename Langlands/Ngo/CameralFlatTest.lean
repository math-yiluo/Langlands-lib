import Langlands.Ngo.CameralFactorization
import Langlands.Ngo.CameralWallCoordinates
import Langlands.GroupScheme.FixedWeil.UnitExtension

/-! # Testing the inverse on flat algebras -/

noncomputable section
universe u v z
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme

namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

section Universal

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]

private theorem flat_coord [Flat G.X.hom] : Module.Flat R (Lie.coordinateAlgebra G) := by
  have : IsIso (Lie.coordinateIso G).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (Lie.coordinateIso G).hom))
  have h : Flat ((algSpec R).obj (op (Lie.coordinateAlgebra G))).hom := by
    have h' : Flat ((Lie.coordinateIso G).hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h'
  rw [algSpec_obj_hom, Flat.SpecMap_iff] at h
  exact RingHom.flat_algebraMap_iff.mp h

private def univ : G.affinePoints (Lie.coordinateAlgebra G) := (Lie.coordinateIso G).hom

private def ev {A : CommAlgCat.{u} R} (x : G.affinePoints A) : Lie.coordinateAlgebra G ⟶ A :=
  CommAlgCat.ofHom (Lie.pointCoordinates G x)

private theorem eval_univ {A : CommAlgCat.{u} R} (x : G.affinePoints A) :
    G.affinePointMap (ev G x) (univ G) = x :=
  (Lie.pointCoordinates G).symm_apply_apply x

private theorem ev_map {A B : CommAlgCat.{u} R} (f : A ⟶ B) (x : G.affinePoints A) :
    ev G (G.affinePointMap f x) = ev G x ≫ f :=
  CommAlgCat.hom_ext (Lie.pointCoordinates_naturality G f.hom x)

variable {G} {H : GroupScheme (Spec R)} [IsAffineHom H.X.hom]
    [Flat G.X.hom] [Flat H.X.hom]

private theorem iso_of_flat_bijective (j : G.affinePointFunctor ⟶ H.affinePointFunctor)
    (hj : ∀ A : CommAlgCat.{u} R, Module.Flat R A → Function.Bijective (j.app A)) :
    IsIso j := by
  obtain ⟨x, hx⟩ := (hj _ (flat_coord H)).2 (univ H)
  let inv (A : CommAlgCat.{u} R) (y : H.affinePoints A) :=
    G.affinePointMap (ev H y) x
  have right (A : CommAlgCat.{u} R) (y : H.affinePoints A) : j.app A (inv A y) = y := by
    have h := ConcreteCategory.congr_hom (j.naturality (ev H y)) x
    change j.app A (inv A y) = H.affinePointMap (ev H y) (j.app _ x) at h
    rw [h, hx, eval_univ]
  have left : inv _ (j.app _ (univ G)) = univ G :=
    (hj _ (flat_coord G)).1 (right _ _)
  have (A : CommAlgCat.{u} R) : IsIso (j.app A) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine Function.bijective_iff_has_inverse.mpr ⟨inv A, ?_, right A⟩
    intro y
    have h := ConcreteCategory.congr_hom (j.naturality (ev G y)) (univ G)
    change j.app A (G.affinePointMap (ev G y) (univ G)) =
      H.affinePointMap (ev G y) (j.app _ (univ G)) at h
    rw [eval_univ] at h
    change inv A (j.app A y) = y
    rw [h]
    unfold inv
    rw [ev_map, affinePointMap_comp]
    change G.affinePointMap (ev G y) (inv _ (j.app _ (univ G))) = y
    rw [left, eval_univ]
  exact NatIso.isIso_of_isIso_app j

/-- Compare affine flat group schemes by bijectivity on flat coefficient
algebras, allowing the target to be presented by an isomorphic functor. -/
theorem iso_of_flat {F : CommAlgCat.{u} R ⥤ GrpCat.{u}}
    (e : H.affinePointFunctor ≅ F) (j : G.affinePointFunctor ⟶ F)
    (hj : ∀ A : CommAlgCat.{u} R, Module.Flat R A → Function.Bijective (j.app A)) :
    IsIso j := by
  have h : IsIso (j ≫ e.inv) := iso_of_flat_bijective _ fun A hA =>
    ((ConcreteCategory.isIso_iff_bijective (e.inv.app A)).mp inferInstance).comp (hj A hA)
  have he : j ≫ e.inv ≫ e.hom = j := by simp
  rw [← he, ← Category.assoc]
  infer_instance

end Universal

section Fixed

variable {k : Type u} [Field k] {ι : Type v} {X : Type u} {Y : Type z}
    [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
    {A B : Test k P}

theorem fixed_inj [Module.Flat (toralInvariants k P) (toralAlgebra k X)]
    (f : A ⟶ B) (hf : Function.Injective f) : Function.Injective ((fixed k P).map f) := by
  intro x y h
  apply Subtype.ext
  apply MonoidHom.ext
  intro m
  apply FixedWeil.extendUnit_injective (B := toralAlgebra k X) hf
  exact DFunLike.congr_fun (congrArg Subtype.val h) m

variable [Finite ι]

theorem regular_bijective {H : Test k P ⥤ GrpCat.{u}} {j : H ⟶ fixed k P}
    (hj : IsRegularIso P j) (A : Test k P)
    (hu : IsUnit (algebraMap (toralInvariants k P) A (rootDiscriminant k P))) :
    Function.Bijective (j.app A) := by
  let F := AffineWeil.restrictScalars (toralInvariants k P) A
  have : IsIso (Functor.whiskerLeft F j) := hj A hu
  let B := CommAlgCat.of (CommRingCat.of A) A
  have hb : Function.Bijective ((Functor.whiskerLeft F j).app B) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  change Function.Bijective (j.app (F.obj B)) at hb
  have he : F.obj B = A := by
    have ha : Algebra.compHom B (algebraMap (toralInvariants k P) A) =
        (inferInstance : Algebra (toralInvariants k P) A) := Algebra.algebra_ext _ _ fun _ => rfl
    exact congrArg (fun a => @CommAlgCat.of (toralInvariants k P) _ A _ a) ha
  rwa [he] at hb

local notation "R" => toralInvariants k P
local notation "d" => rootDiscriminant k P

variable {G H : GroupScheme (Spec (CommRingCat.of (toralInvariants k P)))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Flat G.X.hom] [Flat H.X.hom]
    [Module.Flat (toralInvariants k P) (toralAlgebra k X)] [IsDomain (toralInvariants k P)]

/-- It suffices to extend the inverse from the discriminant complement
on flat tests. Both coordinate algebras are among these tests. -/
theorem factor_iso_of_extension (e : H.affinePointFunctor ≅ rootFunctor k P)
    (j : G.affinePointFunctor ⟶ fixed k P) (hj : IsRegularIso P j)
    (hm : ∀ A a, j.app A a ∈ rootPoints k P A) (hd : d ≠ 0)
    (hext : ∀ (A : Test k P) [Module.Flat R A] (T : Type u) [CommRing T] [Algebra R T]
      [Algebra A T] [IsScalarTower R A T] [IsLocalization.Away (algebraMap R A d) T]
      (a : fixedPoints k P A), a ∈ rootPoints k P A →
      ∀ x : Lie.AffinePoints G T,
      j.app (CommAlgCat.of (CommRingCat.of R) T) x =
        (fixed k P).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A T)) a →
      ∃ y : Lie.AffinePoints G A, Lie.affineMap G (IsScalarTower.toAlgHom R A T) y = x) :
    IsIso (factor j hm) := by
  apply iso_of_flat e
  intro A hA
  let T := Localization.Away (algebraMap R A d)
  let B := CommAlgCat.of (CommRingCat.of R) T
  let f : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom R A T)
  have hf : Function.Injective f := away_injective d hd T
  have hu : IsUnit (algebraMap R T d) := by
    rw [IsScalarTower.algebraMap_apply R A T]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hb := regular_bijective hj B hu
  have hn (y : G.affinePoints A) :
      j.app B (G.affinePointMap f y) = (fixed k P).map f (j.app A y) :=
    ConcreteCategory.congr_hom (j.naturality f) y
  constructor
  · intro y z hyz
    have h : j.app A y = j.app A z := congrArg Subtype.val hyz
    apply affineMap_inj (G := G) f.hom hf
    apply hb.1
    exact (hn y).trans ((congrArg ((fixed k P).map f) h).trans (hn z).symm)
  · intro a
    obtain ⟨x, hx⟩ := hb.2 ((fixed k P).map f a.val)
    obtain ⟨y, hy⟩ := hext A T a.val a.property x hx
    refine ⟨y, Subtype.ext ?_⟩
    apply fixed_inj f hf
    change (fixed k P).map f (j.app A y) = (fixed k P).map f a.val
    change G.affinePointMap f y = x at hy
    rw [← hn, hy, hx]

end Fixed
end Langlands.Ngo.Cameral.Wall
