import Langlands.Ngo.Hitchin.PicardExtension
import Langlands.GroupScheme.Torus.Lattice

/-! # Sums of homomorphisms and finite powers on Picard components -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  {J K : CommGroupScheme X.left} [IsAffineHom J.X.hom] [IsAffineHom K.X.hom]
  [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  [Flat K.X.hom] [LocallyOfFinitePresentation K.X.hom]

/-- Extension along a sum is computed by the contracted product of the two
extensions of the same torsor. -/
theorem picardComponentsMap_add (f g : J ⟶ K) (x : picardComponents X J) :
    picardComponentsMap X (f + g) x = picardComponentsMap X f x + picardComponentsMap X g x := by
  obtain ⟨P, rfl⟩ := picardClass_surjective X J x
  obtain ⟨Q, ⟨a⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom f) P
  obtain ⟨R, ⟨b⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom g) P
  let D := picardProduct X K Q R
  have c : Along (CommGroupScheme.groupHom (f + g)) P D.Q := by
    refine ⟨lift a.hom b.hom ≫ D.q, ?_⟩
    intro V h p
    rw [comp_lift_assoc, comp_lift_assoc, a.equivariant, b.equivariant, D.smul_left,
      D.smul_right, comp_groupHom_add, mul_smul]
  rw [picardComponentsMap_class X (f + g) c, picardComponentsMap_class X f a,
    picardComponentsMap_class X g b, picardClass_product X K D]

/-- Extension evaluated on a fixed class, additive in the homomorphism. -/
def picardEvaluation (K : CommGroupScheme X.left) [IsAffineHom K.X.hom] [Flat K.X.hom]
    [LocallyOfFinitePresentation K.X.hom] (x : picardComponents X J) :
    (J ⟶ K) →+ picardComponents X K where
  toFun f := picardComponentsMap X f x
  map_zero' := by
    have h := picardComponentsMap_add X (0 : J ⟶ K) 0 x
    rw [zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  map_add' f g := picardComponentsMap_add X f g x

@[simp] theorem picardComponentsMap_zero (x : picardComponents X J) :
    picardComponentsMap X (0 : J ⟶ K) x = 0 := (picardEvaluation X K x).map_zero

theorem picardComponentsMap_sub (f g : J ⟶ K) (x : picardComponents X J) :
    picardComponentsMap X (f - g) x = picardComponentsMap X f x - picardComponentsMap X g x :=
  map_sub (picardEvaluation X K x) f g

theorem picardComponentsMap_sum {I : Type v} (s : Finset I) (f : I → (J ⟶ K))
    (x : picardComponents X J) :
    picardComponentsMap X (∑ i ∈ s, f i) x = ∑ i ∈ s, picardComponentsMap X (f i) x :=
  map_sum (picardEvaluation X K x) f s

/-- Coordinates expressing `K` as a finite power of `J` over `S`. -/
structure PowerCoordinates {S : Scheme.{u}} (J K : CommGroupScheme S) (I : Type v) [Fintype I] where
  proj : I → (K ⟶ J)
  single : I → (J ⟶ K)
  diag : ∀ i, single i ≫ proj i = 𝟙 J
  offDiag : ∀ i j, i ≠ j → single i ≫ proj j = 0
  total : (∑ i, proj i ≫ single i) = 𝟙 K

namespace PowerCoordinates

/-- The coordinate characters and cocharacters of a split torus. -/
def split (S : Scheme.{u}) (I : Type u) [Fintype I] :
    PowerCoordinates (Gm S) (splitTorus.commGroupScheme S I) I where
  proj := splitTorus.proj S I
  single := splitTorus.single S I
  diag i := by rw [splitTorus.single_comp_proj, ite_eq_left rfl]
  offDiag i j h := by rw [splitTorus.single_comp_proj, ite_eq_right h]
  total := splitTorus.sum_proj_comp_single S I

variable {X} {I : Type v} [Fintype I] (D : PowerCoordinates J K I)

theorem decompose (x : picardComponents X K) :
    ∑ i, picardComponentsMap X (D.single i) (picardComponentsMap X (D.proj i) x) = x := by
  simp_rw [← picardComponentsMap_comp]
  rw [← picardComponentsMap_sum, D.total, picardComponentsMap_id]

/-- The projection homomorphisms on components identify a power with the
corresponding power of the component group. -/
def components : picardComponents X K ≃+ (I → picardComponents X J) where
  toFun x i := picardComponentsMap X (D.proj i) x
  invFun y := ∑ i, picardComponentsMap X (D.single i) (y i)
  map_add' x y := funext fun i => map_add (picardComponentsMap X (D.proj i)) x y
  left_inv := D.decompose
  right_inv y := by
    funext j
    change picardComponentsMap X (D.proj j) (∑ i, picardComponentsMap X (D.single i) (y i)) = y j
    rw [map_sum, Finset.sum_eq_single j]
    · rw [← picardComponentsMap_comp, D.diag, picardComponentsMap_id]
    · intro i _ h
      rw [← picardComponentsMap_comp, D.offDiag i j h, picardComponentsMap_zero]
    · simp

@[simp] theorem components_apply (x : picardComponents X K) (i : I) :
    D.components x i = picardComponentsMap X (D.proj i) x := rfl

theorem components_symm (y : I → picardComponents X J) :
    D.components.symm y = ∑ i, picardComponentsMap X (D.single i) (y i) := rfl

end PowerCoordinates
end Langlands.Ngo.Hitchin
