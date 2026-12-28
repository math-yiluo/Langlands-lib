import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Lie.DualCommutator
import Langlands.GroupScheme.TwistedFixedLift

/-! # The tangent Lie bracket and arbitrary changes of base ring -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  (G : GroupScheme (Spec (CommRingCat.of R))) [IsAffineHom G.X.hom]
  (A : Type u) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "Gₛ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap R S)) G

private local instance : IsAffineHom (Gₛ).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap R S))
  infer_instance

local instance kernelRingLie {k : Type u} [CommRing k] (H : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom H.X.hom] (B : Type u) [CommRing B] [Algebra k B] :
    LieRing (Additive (lieKernel H B)) :=
  instAffineKernelLieRing (R := CommRingCat.of k) (A := B) H

local instance kernelRingAlgebra {k : Type u} [CommRing k] (H : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom H.X.hom] (B : Type u) [CommRing B] [Algebra k B] :
    LieAlgebra B (Additive (lieKernel H B)) :=
  instAffineKernelLieAlgebra (R := CommRingCat.of k) (A := B) H

set_option maxRecDepth 4096 in
private theorem bracket_of_injective_direction
    {B : Type u} [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (i : A →ₐ[S] B) (δ ε : B) (hδ : δ * δ = 0) (hε : ε * ε = 0)
    (hεδ : ε * δ * (ε * δ) = 0)
    (hinj : Function.Injective (dualLift (CommRingCat.of R) (i.restrictScalars R) (ε * δ) hεδ))
    (x y : Additive (lieKernel Gₛ A)) :
    kernelBaseChangeLinearEquiv R S G A ⁅x, y⁆ =
      ⁅kernelBaseChangeLinearEquiv R S G A x, kernelBaseChangeLinearEquiv R S G A y⁆ := by
  have hn (t : B) (ht : t * t = 0) (p : AffinePoints Gₛ (DualNumber A)) :
      affineBaseChangeEquiv R S G B (affineMap Gₛ (dualLift (CommRingCat.of S) i t ht) p) =
        affineMap G (dualLift (CommRingCat.of R) (i.restrictScalars R) t ht)
          (affineBaseChangeEquiv R S G (DualNumber A) p) := by
    rw [affineBaseChangeEquiv_naturality]
    rfl
  have e := congrArg (affineBaseChangeEquiv R S G B)
    (commutator_dualLift Gₛ i δ ε hδ hε hεδ y.toMul x.toMul)
  simp only [map_mul, map_inv, hn] at e
  apply Additive.toMul.injective
  apply Subtype.ext
  apply TwistedFixed.affineMap_injective (H := G) _ hinj
  exact e.symm.trans (commutator_dualLift G (i.restrictScalars R) δ ε hδ hε hεδ
    (kernelBaseChangeEquiv R S G A y.toMul) (kernelBaseChangeEquiv R S G A x.toMul))

/-- Pullback of an affine group scheme preserves the tangent bracket at every test algebra. -/
theorem kernelBaseChangeLinearEquiv_lie_ring (x y : Additive (lieKernel Gₛ A)) :
    kernelBaseChangeLinearEquiv R S G A ⁅x, y⁆ =
      ⁅kernelBaseChangeLinearEquiv R S G A x, kernelBaseChangeLinearEquiv R S G A y⁆ := by
  let i : A →ₐ[S] DualNumber (DualNumber A) :=
    (TrivSqZeroExt.inlAlgHom S (DualNumber A) (DualNumber A)).comp
      (TrivSqZeroExt.inlAlgHom S A A)
  let δ : DualNumber (DualNumber A) := TrivSqZeroExt.inl DualNumber.eps
  let ε : DualNumber (DualNumber A) := DualNumber.eps
  have hδ : δ * δ = 0 := by
    let j := TrivSqZeroExt.inlAlgHom S (DualNumber A) (DualNumber A)
    change j DualNumber.eps * j DualNumber.eps = 0
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hε : ε * ε = 0 := DualNumber.eps_mul_eps
  have hεδ : ε * δ * (ε * δ) = 0 :=
    (mul_mul_mul_comm ε δ ε δ).trans (by rw [hε, zero_mul])
  refine bracket_of_injective_direction R S G A i δ ε hδ hε hεδ ?_ x y
  intro b c hbc
  have hfst := congrArg (fun z : DualNumber (DualNumber A) => z.fst.fst) hbc
  have hsnd := congrArg (fun z : DualNumber (DualNumber A) => z.snd.snd) hbc
  simp [dualLift, DualNumber.lift_apply_apply, i, ε, δ] at hfst hsnd
  exact TrivSqZeroExt.ext hfst hsnd

/-- The canonical linear comparison for a change of base ring as a Lie equivalence. -/
def ringBaseChangeLieEquiv :
    Additive (lieKernel Gₛ A) ≃ₗ⁅A⁆ Additive (lieKernel G A) :=
  { kernelBaseChangeLinearEquiv R S G A with
    map_lie' := fun {x y} => kernelBaseChangeLinearEquiv_lie_ring R S G A x y }

end Langlands.GroupScheme.Lie
