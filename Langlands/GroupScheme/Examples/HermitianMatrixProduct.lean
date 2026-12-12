import Langlands.GroupScheme.Examples.HermitianMatrixSplitting
import Mathlib.Algebra.Group.Pi.Units

/-! # Products of Hermitian matrix groups -/

noncomputable section

namespace Langlands.GroupScheme.HermitianMatrix

open SU3Root

universe u v w

variable {I : Type u} {A : I → Type v} [∀ i, CommRing (A i)]
  {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- The involution acting on each coefficient factor separately. -/
def productInvolution (c : ∀ i, RingInvolution (A i)) : RingInvolution (∀ i, A i) where
  bar :=
    { toFun := fun x i => (c i).bar (x i)
      invFun := fun x i => (c i).bar (x i)
      left_inv := fun x => funext fun i => (c i).bar_bar (x i)
      right_inv := fun x => funext fun i => (c i).bar_bar (x i)
      map_mul' := fun x y => funext fun i => map_mul (c i).bar (x i) (y i)
      map_add' := fun x y => funext fun i => map_add (c i).bar (x i) (y i) }
  involutive := fun x => funext fun i => (c i).bar_bar (x i)

variable {c : ∀ i, RingInvolution (A i)}

/-- The Gram matrix projected to a coefficient factor. -/
def Form.project (H : Form (productInvolution c) ι) (i : I) : Form (c i) ι :=
  H.map (Pi.evalRingHom A i) (fun _ => rfl)

/-- For a product of coefficient rings with componentwise involution, the
determinant-one isometries form the product of those of the projected forms. -/
def specialUnitaryPiEquiv (H : Form (productInvolution c) ι) :
    specialUnitarySubgroup H ≃* ∀ i, specialUnitarySubgroup (H.project i) := by
  let e : Matrix.GeneralLinearGroup ι (∀ i, A i) ≃* ∀ i, Matrix.GeneralLinearGroup ι (A i) :=
    (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv).trans MulEquiv.piUnits
  let f : specialUnitarySubgroup H →* ∀ i, specialUnitarySubgroup (H.project i) :=
    MonoidHom.pi fun i => coefficientMap (Pi.evalRingHom A i) (fun _ => rfl) rfl
  have hf (x : specialUnitarySubgroup H) (i : I) : (f x i).1 = e x.1 i := by
    apply Units.ext
    rfl
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply e.injective
    funext i
    rw [← hf, ← hf, h]
  · intro y
    let g := e.symm (fun i => (y i).1)
    have hg (i : I) : Matrix.GeneralLinearGroup.map (Pi.evalRingHom A i) g = (y i).1 := by
      have hi := congrFun (e.apply_symm_apply fun i => (y i).1) i
      exact (Units.ext (by rfl)).trans hi
    refine ⟨⟨g, ?_⟩, ?_⟩
    · rw [mem_specialUnitarySubgroup]
      constructor
      · ext r s i
        have hmap : (Pi.evalRingHom A i).mapMatrix
            (adjoint (productInvolution c) g.val * H.gram.val * g.val) = (H.project i).gram.val := by
          rw [map_mul, map_mul]
          rw [show (Pi.evalRingHom A i).mapMatrix (adjoint (productInvolution c) g.val) =
            adjoint (c i) ((Pi.evalRingHom A i).mapMatrix g.val) from
            (adjoint_map (Pi.evalRingHom A i) (fun _ => rfl) g.val).symm]
          change adjoint (c i) (Matrix.GeneralLinearGroup.map (Pi.evalRingHom A i) g).val *
              (H.project i).gram.val * (Matrix.GeneralLinearGroup.map (Pi.evalRingHom A i) g).val = _
          rw [hg]
          exact (y i).2.1
        exact congrArg (fun X : Matrix ι ι (A i) => X r s) hmap
      · apply Units.ext
        funext i
        change (Pi.evalRingHom A i) (g.val.det) = 1
        rw [RingHom.map_det]
        change (Matrix.GeneralLinearGroup.map (Pi.evalRingHom A i) g).val.det = 1
        rw [hg]
        exact specialUnitary_det (y i)
    · funext i
      apply Subtype.ext
      rw [hf]
      exact congrFun (e.apply_symm_apply fun i => (y i).1) i

end Langlands.GroupScheme.HermitianMatrix
