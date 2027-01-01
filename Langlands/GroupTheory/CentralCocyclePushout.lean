import Langlands.GroupTheory.CentralCocycle
import Langlands.GroupTheory.CocycleMap
import Langlands.GroupTheory.CocycleExtensionBijective
import Langlands.GroupTheory.ExtensionCentralPushout
import Langlands.Covering.KazhdanPatterson.PushoutComparison

/-! # Coefficient change as a central pushout in cocycle coordinates -/

namespace Langlands.CentralTwoCocycle

open Langlands.GroupTheory
open NormalizedTwoCocycle.Extension
attribute [local instance] Langlands.trivialCoefficientAction

variable {G A B H : Type*} [Group G] [CommGroup A] [CommGroup B] [Group H]
  (σ : CentralTwoCocycle G A) (f : A →* B)

theorem groupExtension_central : σ.groupExtension.inl.range ≤ Subgroup.center σ.Extension := by
  rintro _ ⟨a, rfl⟩
  exact σ.inl_mem_center a

/-- Apply `f` in the first coordinate and keep the base fixed. -/
def changeCoefficients : σ.Extension →* (σ.map f).Extension :=
  let d : NormalizedTwoCocycle.MapData σ (σ.map f) f (MonoidHom.id G) :=
    { cochain := fun _ => 1
      equivariant := fun _ _ => rfl
      compatible := by intro g h; simp }
  d.toMonoidHom

@[simp] theorem changeCoefficients_left (x : σ.Extension) :
    (σ.changeCoefficients f x).left = f x.left := mul_one _

@[simp] theorem changeCoefficients_right (x : σ.Extension) :
    (σ.changeCoefficients f x).right = x.right := rfl

@[simp] theorem changeCoefficients_inl (a : A) :
    σ.changeCoefficients f (inl σ a) = inl (σ.map f) (f a) := by
  apply NormalizedTwoCocycle.Extension.ext <;> simp

variable (u : B →* H) (v : σ.Extension →* H)
  (comm : ∀ b x, Commute (u b) (v x)) (agree : ∀ a, u (f a) = v (inl σ a))

/-- Extend commuting homomorphisms that agree on the old coefficients. -/
def liftMap (comm : ∀ b x, Commute (u b) (v x)) (agree : ∀ a, u (f a) = v (inl σ a)) :
    (σ.map f).Extension →* H where
  toFun x := u x.left * v (sectionMap σ x.right)
  map_one' := by
    change u 1 * v 1 = 1
    simp
  map_mul' x y := by
    change u (x.left * y.left * f (σ (x.right, y.right))) *
      v (sectionMap σ (x.right * y.right)) = _
    rw [map_mul u, map_mul u, agree, mul_assoc, ← map_mul v, ← sectionMap_mul, map_mul v]
    rw [mul_assoc, ← mul_assoc (u y.left), (comm _ _).eq, mul_assoc, mul_assoc]

@[simp] theorem liftMap_inl (b : B) :
    σ.liftMap f u v comm agree (inl (σ.map f) b) = u b := by
  change u b * v 1 = u b
  rw [map_one, mul_one]

@[simp] theorem liftMap_changeCoefficients (x : σ.Extension) :
    σ.liftMap f u v comm agree (σ.changeCoefficients f x) = v x := by
  change u (σ.changeCoefficients f x).left * v (sectionMap σ x.right) = v x
  rw [changeCoefficients_left, agree, ← map_mul, inl_mul_sectionMap]

theorem liftMap_unique (w : (σ.map f).Extension →* H)
    (hu : ∀ b, w (inl (σ.map f) b) = u b)
    (hv : ∀ x, w (σ.changeCoefficients f x) = v x) : w = σ.liftMap f u v comm agree := by
  apply MonoidHom.ext
  intro x
  have h : σ.changeCoefficients f (sectionMap σ x.right) = sectionMap (σ.map f) x.right := by
    apply NormalizedTwoCocycle.Extension.ext <;> simp
  change w x = u x.left * v (sectionMap σ x.right)
  rw [← hu, ← hv, h, ← map_mul, inl_mul_sectionMap]

/-- Regard the new abelian coefficients as central. -/
def toCenter (f : A →* B) : A →* Subgroup.center B :=
  f.codRestrict _ (fun _ => Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _)

private theorem pushout_agree (a : A) :
    centralPushoutInl σ.groupExtension σ.groupExtension_central (toCenter f) (f a) =
      centralPushoutFromOld σ.groupExtension σ.groupExtension_central (toCenter f) (inl σ a) :=
  DFunLike.congr_fun (centralPushout_agree σ.groupExtension σ.groupExtension_central (toCenter f)) a

private theorem projection_pair (x : (σ.map f).Extension) :
    centralPushoutProjection σ.groupExtension σ.groupExtension_central (toCenter f)
      (centralPushoutInl σ.groupExtension σ.groupExtension_central (toCenter f) x.left *
       centralPushoutFromOld σ.groupExtension σ.groupExtension_central (toCenter f)
         (sectionMap σ x.right)) = x.right := by
  let S := σ.groupExtension
  let hS := σ.groupExtension_central
  let j := toCenter f
  change centralPushoutProjection S hS j (centralPushoutInl S hS j x.left *
    centralPushoutFromOld S hS j (sectionMap σ x.right)) = x.right
  rw [map_mul, show centralPushoutProjection S hS j (centralPushoutInl S hS j x.left) = 1 from
    DFunLike.congr_fun (centralPushoutProjection_comp_inl S hS j) x.left, one_mul]
  rfl

/-- The two central pushout models are isomorphic over the base and new coefficients. -/
noncomputable def mapEquivPushout :
    (σ.map f).Extension ≃* CentralPushout σ.groupExtension σ.groupExtension_central (toCenter f) :=
  let S := σ.groupExtension
  let hS := σ.groupExtension_central
  let j := toCenter f
  let i := centralPushoutInl S hS j
  let r := centralPushoutFromOld S hS j
  let c := centralPushout_commute S hS j
  let e := σ.pushout_agree f
  mulEquivOfGroupExtension (centralPushoutExtension S hS j) (φ := MonoidHom.id G)
    Function.bijective_id (σ.liftMap f i r c e) (σ.projection_pair f) (σ.liftMap_inl f i r c e)

@[simp] theorem mapEquivPushout_inl (b : B) :
    σ.mapEquivPushout f (inl (σ.map f) b) =
      centralPushoutInl σ.groupExtension σ.groupExtension_central (toCenter f) b :=
  σ.liftMap_inl f _ _ (centralPushout_commute σ.groupExtension σ.groupExtension_central
    (toCenter f)) (σ.pushout_agree f) b

@[simp] theorem mapEquivPushout_changeCoefficients (x : σ.Extension) :
    σ.mapEquivPushout f (σ.changeCoefficients f x) =
      centralPushoutFromOld σ.groupExtension σ.groupExtension_central (toCenter f) x :=
  σ.liftMap_changeCoefficients f _ _ (centralPushout_commute σ.groupExtension σ.groupExtension_central
    (toCenter f)) (σ.pushout_agree f) x

@[simp] theorem projection_mapEquivPushout (x : (σ.map f).Extension) :
    centralPushoutProjection σ.groupExtension σ.groupExtension_central (toCenter f)
      (σ.mapEquivPushout f x) = x.right := σ.projection_pair f x

end Langlands.CentralTwoCocycle
