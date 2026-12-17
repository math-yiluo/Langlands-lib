import Langlands.Ngo.CameralComparison
import Langlands.Ngo.CameralSectionPoints

/-! # Evaluation of a cameral comparison over a tower of algebras -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct
universe u v z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum I X Y)
  {A C : Type u} [CommRing A] [CommRing C]

section Rings
local notation "R" => toralInvariants k P
local notation "B" => toralAlgebra k X

section
variable [Algebra (toralInvariants k P) A] [Algebra (toralInvariants k P) C]

/-- Evaluation at a lift over a prescribed algebra structure on the test. -/
def evalAt (x : B →ₐ[R] A) : B ⊗[R] A →ₐ[R] A :=
  Algebra.TensorProduct.lift x (AlgHom.id R A) (fun _ _ => Commute.all _ _)

@[simp] theorem evalAt_tmul (x : B →ₐ[R] A) (b : B) (a : A) :
    evalAt P x (b ⊗ₜ[R] a) = x b * a :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem evalAt_map (x : B →ₐ[R] A) (f : A →ₐ[R] C) (t : B ⊗[R] A) :
    evalAt P (f.comp x) (Algebra.TensorProduct.map (AlgHom.id R B) f t) = f (evalAt P x t) := by
  induction t using TensorProduct.inductionOn
  · simp
  · rename_i ih jh; rw [map_add, map_add, map_add, map_add, ih, jh]

local notation "test" A => CommAlgCat.of (CommRingCat.of R) A

/-- Character evaluation of an equivariant point at a lift. -/
def evalPoint (x : B →ₐ[R] A) (y : fixedPoints k P (test A)) : Multiplicative X →* Aˣ :=
  (Units.map (evalAt P x).toMonoidHom).comp y.val

theorem evalPoint_map (x : B →ₐ[R] A) (f : A →ₐ[R] C) (y : fixedPoints k P (test A))
    (l : Multiplicative X) :
    evalPoint P (f.comp x) ((fixed k P).map (CommAlgCat.ofHom f) y) l =
      Units.map f.toMonoidHom (evalPoint P x y l) :=
  Units.ext (evalAt_map P x f (y.val l))

end

/-- To prove a property for any lift over a tower, it suffices to use the algebra
structure induced from the lift itself. -/
theorem lift_induction [Algebra k A]
    (Q : ∀ [Algebra R A] [IsScalarTower k R A], (B →ₐ[R] A) → Prop)
    (hQ : ∀ y : B →ₐ[k] A,
      letI := (y.comp (R).val).toRingHom.toAlgebra
      ∀ [IsScalarTower k R A], Q ({ y.toRingHom with commutes' := fun _ => rfl }))
    [inst : Algebra R A] [IsScalarTower k R A] (x : B →ₐ[R] A) : Q x := by
  let y := x.restrictScalars k
  suffices ∀ y : B →ₐ[k] A, inst = (y.comp (R).val).toRingHom.toAlgebra →
      ∀ x' : B →ₐ[R] A, x'.toRingHom = y.toRingHom → Q x' by
    exact this y (Algebra.algebra_ext _ _ fun r => (x.commutes r).symm) x rfl
  clear y x
  intro y e
  subst inst
  let := (y.comp (R).val).toRingHom.toAlgebra
  intro x' hx'
  have eq' : x' = (show B →ₐ[R] A from
      { y.toRingHom with commutes' := fun _ => rfl }) := AlgHom.ext fun r => DFunLike.congr_fun hx' r
  rw [eq']
  exact hQ y

end Rings

section Pinned
variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
  {j : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k p.rootDatum}
  [Algebra k A]

local notation "S" => toralInvariants k p.rootDatum
local notation "U" => CommAlgCat.of (CommRingCat.of S) A

set_option maxHeartbeats 700000 in
/-- The comparison formula with an already specified algebra structure over the quotient. -/
theorem IsComparison.evalAt (hj : IsComparison p b ε j)
    [inst : Algebra S A] [htow : IsScalarTower k S A]
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[S] A)
    (hx : IsUnit (algebraMap S A (rootDiscriminant k p.rootDatum)))
    (ξ : lieKernel p.torus.toGrp A) (hξ : IsToralTangent ξ (x.restrictScalars k))
    (g : Lie.AffinePoints G A)
    (hg : Lie.vectorPoints G A (G.adjoint A g (toralVector p ξ)) =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k S A)).op ≫ ε)
    (a : affinePoints (regularCentralizer b ε) U) :
    ∃ t : Lie.AffinePoints p.torus.toGrp A,
      (a ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
        pullback.fst G.X.hom (toralBase k p.rootDatum).hom =
          (g * (t ≫ p.inclusion.hom.hom) * g⁻¹).left ∧
      ∀ l : characterLattice p.torus,
        evalPoint p.rootDatum x (j.app U a) (.ofAdd l) = SplitCharacterPoint.value l t := by
  revert inst htow x hx ξ g a
  apply lift_induction p.rootDatum (A := A)
  intro y ht hx ξ hξ g hg a
  exact hj A y hx ξ hξ g hg a

end Pinned
end Langlands.Ngo.Cameral
