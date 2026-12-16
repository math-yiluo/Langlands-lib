import Langlands.GroupScheme.Loop.CosetMap
import Langlands.GroupScheme.TorsorInverse

/-! # Multiplication of framed torsors by contracted product -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} [IsCommMonObj J.X]

instance discGroup_comm : IsCommMonObj (discGroup J A).X := by
  change IsCommMonObj ((Over.pullback (discSpec A).hom).obj J.X)
  infer_instance

namespace Framed

/-- The frame on a contracted product is the image of the two frames. -/
def product (x y : Framed J A) (D : ContractedProduct x.P y.P) : Framed J A where
  P := D.Q
  frame := lift x.frame y.frame ≫ D.q

theorem Rel.product {x y x' y' : Framed J A} (hx : x.Rel x') (hy : y.Rel y')
    (D : ContractedProduct x.P y.P) (E : ContractedProduct x'.P y'.P) :
    (x.product y D).Rel (x'.product y' E) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨D.map E u v, ?_⟩
  change (lift x.frame y.frame ≫ D.q) ≫ (D.map E u v).iso.hom =
    lift x'.frame y'.frame ≫ E.q
  rw [Category.assoc, D.lift_map, hu, hv]

end Framed

namespace Picard

variable (ht : TwistedTorsorStatement.{u}) [IsAffineHom J.X.hom]

private theorem exists_product (ht : TwistedTorsorStatement.{u}) (x y : Framed J A) :
    Nonempty (ContractedProduct x.P y.P) := by
  have : IsAffineHom (discGroup J A).X.hom := by
    change IsAffineHom (pullback.snd J.X.hom (discSpec A).hom)
    set_option backward.isDefEq.respectTransparency false in
      exact MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom J.X.hom)
  exact ContractedProduct.nonempty ht x.P y.P

/-- Multiplication on isomorphism classes, using a choice of contracted products. -/
def mul (x y : Grassmannian J A) : Grassmannian J A :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (a.product b (exists_product ht a b).some))
    (fun _ _ _ _ ha hb => Quotient.sound (Framed.Rel.product ha hb _ _)) x y

theorem mul_mk (x y : Framed J A) (D : ContractedProduct x.P y.P) :
    mul ht (Quotient.mk _ x) (Quotient.mk _ y) = Quotient.mk _ (x.product y D) :=
  Quotient.sound ((Framed.Rel.refl x).product (Framed.Rel.refl y) (exists_product ht x y).some D)

theorem comm (x y : Grassmannian J A) : mul ht x y = mul ht y x := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  let D := (exists_product ht x y).some
  let E := (exists_product ht y x).some
  rw [mul_mk ht x y D, mul_mk ht y x E]
  exact Quotient.sound (show (x.product y D).Rel (y.product x E) from
    ⟨D.braiding E, (Category.assoc _ _ _).trans (D.lift_braiding E x.frame y.frame)⟩)

theorem assoc (x y z : Grassmannian J A) :
    mul ht (mul ht x y) z = mul ht x (mul ht y z) := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  induction z using Quotient.inductionOn with | _ z =>
  let D := (exists_product ht x y).some
  let E := (exists_product ht y z).some
  let U := (exists_product ht (x.product y D) z).some
  let V := (exists_product ht x (y.product z E)).some
  rw [mul_mk ht x y D, mul_mk ht y z E, mul_mk ht _ _ U, mul_mk ht _ _ V]
  apply Quotient.sound
  exact ⟨D.associator U E V, (Category.assoc _ _ _).trans
    (D.lift_associator U E V x.frame y.frame z.frame)⟩

variable [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

theorem mul_loop (g : (loop J).obj A) (x : Framed J A) :
    mul ht (Quotient.mk _ (ofLoop J g)) (Quotient.mk _ x) =
      Quotient.mk _ (show Framed J A from ⟨x.P, (loopEquiv J A).symm g • x.frame⟩) := by
  let D : ContractedProduct (trivial (discGroup J A)) x.P :=
    (exists_product ht (ofLoop J g) x).some
  rw [mul_mk ht _ _ D]
  symm
  apply Quotient.sound
  refine ⟨D.unitHom (1 : 𝟙_ _ ⟶ (discGroup J A).X), ?_⟩
  change ((loopEquiv J A).symm g • x.frame) ≫ _ = lift ((loopEquiv J A).symm g) x.frame ≫ D.q
  refine (D.comp_unitHom (1 : 𝟙_ _ ⟶ (discGroup J A).X) _).trans ?_
  rw [MonObj.comp_one]
  exact (D.smul_right _ _ _).trans ((D.smul_left _ _ _).symm.trans
    (congrArg (fun a : _ ⟶ (discGroup J A).X => lift a x.frame ≫ D.q) (mul_one _)))

def unit (J : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom] (A : CommAlgCat.{u} k) :
    Grassmannian J A := Quotient.mk _ (ofLoop J (1 : (loop J).obj A))

theorem unit_mul (x : Grassmannian J A) : mul ht (unit J A) x = x := by
  induction x using Quotient.inductionOn with | _ x =>
  rw [unit, mul_loop, map_one, one_smul]

theorem loop_mul_loop (g h : (loop J).obj A) :
    mul ht (Quotient.mk _ (ofLoop J g)) (Quotient.mk _ (ofLoop J h)) =
      Quotient.mk _ (ofLoop J (g * h)) := by
  rw [mul_loop]
  unfold ofLoop
  rw [map_mul]
  rfl

theorem inverse_mul_mk (x : Framed J A) :
    mul ht (Quotient.mk _ (show Framed J A from ⟨x.P.inverse, x.frame⟩))
      (Quotient.mk _ x) = unit J A := by
  let y : Framed J A := ⟨x.P.inverse, x.frame⟩
  let D : ContractedProduct x.P.inverse x.P := (exists_product ht y x).some
  rw [mul_mk ht y x D]
  apply Quotient.sound
  refine ⟨x.P.evaluation D, ?_⟩
  change (lift x.frame x.frame ≫ D.q) ≫ (x.P.evaluation D).iso.hom =
    (loopEquiv J A).symm 1
  exact (Category.assoc _ _ _).trans ((x.P.lift_evaluation D x.frame x.frame).trans
    ((x.P.difference_eq (one_smul _ _)).trans (map_one (loopEquiv J A).symm).symm))

theorem exists_inverse (x : Grassmannian J A) : ∃ y, mul ht y x = unit J A := by
  induction x using Quotient.inductionOn with | _ x =>
  exact ⟨_, inverse_mul_mk ht x⟩

/-- The commutative group of framed torsor classes. -/
@[instance_reducible]
def commGroup (J : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsCommMonObj J.X] [IsAffineHom J.X.hom] [Flat J.X.hom]
    [LocallyOfFinitePresentation J.X.hom] (A : CommAlgCat.{u} k) :
    CommGroup (Grassmannian J A) where
  mul := mul ht
  one := unit J A
  inv x := (exists_inverse ht x).choose
  mul_assoc := assoc ht
  mul_comm := comm ht
  one_mul := unit_mul ht
  mul_one x := (comm ht x _).trans (unit_mul ht x)
  inv_mul_cancel x := (exists_inverse ht x).choose_spec

end Picard

end Langlands.GroupScheme.Loop
