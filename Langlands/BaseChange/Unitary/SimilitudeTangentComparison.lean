import Langlands.BaseChange.Unitary.SimilitudeDualNumberKernel
import Langlands.GroupScheme.Lie.Adjoint
import Langlands.Shimura.Unitary.RationalGroupScheme

/-! # The tangent space of a similitude point model -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {k F S A : Type u} [Field k] [Field F] [Algebra k F] [CommRing S]
  [Algebra k S] [Algebra F S] [IsScalarTower k F S] [Ring A] [Algebra k A]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {σ : AlgebraInvolution k A}

/-- Comparisons of field and dual-number points respecting the maps that define
the tangent space and its adjoint action. -/
structure TangentPointModel (G : GroupScheme (Spec (CommRingCat.of k)))
    (σ : AlgebraInvolution k A) (F S : Type u) [Field F] [Algebra k F] [CommRing S]
    [Algebra k S] [Algebra F S] where
  base : Lie.AffinePoints G F ≃* σ.Points S
  dual : Lie.AffinePoints G (DualNumber F) ≃* σ.Points (DualNumber S)
  reduction : ∀ p, σ.pointsMap (TrivSqZeroExt.fstHom k S S) (dual p) =
    base (Lie.reduction G p)
  constant : ∀ g, dual (Lie.constant G g) =
    σ.pointsMap (TrivSqZeroExt.inlAlgHom k S S) (base g)
  scale : ∀ (c : F) (p : Lie.AffinePoints G (DualNumber F)),
    dual (Lie.affineMap G (GeneralLinear.DualNumber.epsilonScaleAlg c) p) =
      σ.pointsMap ((GeneralLinear.DualNumber.epsilonScale (algebraMap F S c)).restrictScalars k)
        (dual p)

namespace TangentPointModel

variable (m : TangentPointModel G σ F S)

private local instance [IsAffineHom G.X.hom] : CommGroup (lieKernel G F) :=
  lieKernelCommGroup G

private local instance [IsAffineHom G.X.hom] : Module F (Additive (lieKernel G F)) :=
  lieKernelModule G

local notation "red" => σ.pointsMap (TrivSqZeroExt.fstHom k S S)
local notation "W" => ((σ.baseChange S).similitudeLieAlgebra.toSubmodule.restrictScalars F)
local notation "E" => dualNumberTensor (k := k) (S := S) (A := A)

private def kernelEquiv : lieKernel G F ≃* (red).ker := by
  have hr (p : Lie.AffinePoints G (DualNumber F)) :
      (red) (m.dual p) = 1 ↔ Lie.reduction G p = 1 := by
    rw [m.reduction, ← m.base.map_one, m.base.injective.eq_iff]
  exact
    { toFun := fun p => ⟨m.dual p.val, (hr p.val).mpr p.property⟩
      invFun := fun p => ⟨m.dual.symm p.val, (hr _).mp (by
        rw [m.dual.apply_symm_apply]
        exact p.property)⟩
      left_inv := fun p => Subtype.ext (m.dual.symm_apply_apply p.val)
      right_inv := fun p => Subtype.ext (m.dual.apply_symm_apply p.val)
      map_mul' := fun p q => Subtype.ext (m.dual.map_mul p.val q.val) }

/-- Compare the actual Lie space with the first-order algebra coordinate. -/
def linearEquiv [IsAffineHom G.X.hom]
    (hS : Function.Injective (algebraMap S (S ⊗[k] A))) :
    Additive (lieKernel G F) ≃ₗ[F] W := by
  let e := m.kernelEquiv.trans (dualKernelEquiv σ hS)
  refine
    { toFun := fun x => (e x.toMul).toAdd
      invFun := fun x => Additive.ofMul (e.symm (Multiplicative.ofAdd x))
      left_inv := fun x => congrArg Additive.ofMul (e.symm_apply_apply x.toMul)
      right_inv := fun x => congrArg Multiplicative.toAdd (e.apply_symm_apply (Multiplicative.ofAdd x))
      map_add' := fun x y => congrArg Multiplicative.toAdd (e.map_mul x.toMul y.toMul)
      map_smul' := ?_ }
  intro c x
  apply Subtype.ext
  rw [lieKernel_smul_toMul G, RingHom.id_apply]
  change (dualKernelEquiv σ hS (m.kernelEquiv (lieKernelScale G c x.toMul))).toAdd.val =
    c • (dualKernelEquiv σ hS (m.kernelEquiv x.toMul)).toAdd.val
  rw [dualKernelEquiv_val, dualKernelEquiv_val]
  change (E ((m.dual (Lie.affineMap G
      (GeneralLinear.DualNumber.epsilonScaleAlg c) x.toMul.val)).val.1.val)).snd =
    c • (E (m.dual x.toMul.val).val.1.val).snd
  rw [m.scale, ← IsScalarTower.algebraMap_smul S c]
  exact dualNumberTensor_epsilonScale_snd (algebraMap F S c) (m.dual x.toMul.val).val.1.val

theorem linearEquiv_val [IsAffineHom G.X.hom]
    (hS : Function.Injective (algebraMap S (S ⊗[k] A)))
    (x : Additive (lieKernel G F)) :
    (m.linearEquiv hS x).val = (E (m.dual x.toMul.val).val.1.val).snd :=
  dualKernelEquiv_val σ hS (m.kernelEquiv x.toMul)

theorem linearEquiv_coefficient [IsAffineHom G.X.hom]
    (hS : Function.Injective (algebraMap S (S ⊗[k] A)))
    (f : S →ₐ[k] S) (x y : Additive (lieKernel G F))
    (h : m.dual y.toMul.val = σ.pointsMap
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) f)
      (m.dual x.toMul.val)) :
    (m.linearEquiv hS y).val = changeCoefficients f (m.linearEquiv hS x).val := by
  rw [m.linearEquiv_val hS y, m.linearEquiv_val hS x, h]
  exact dualNumberTensor_coefficient_snd f
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) f)
    (fun _ => rfl) (m.dual x.toMul.val).val.1.val

theorem linearEquiv_adjoint [IsAffineHom G.X.hom]
    (hS : Function.Injective (algebraMap S (S ⊗[k] A)))
    (g : Lie.AffinePoints G F) (x : Additive (lieKernel G F)) :
    (m.linearEquiv hS (adjoint G F g x)).val =
      (m.base g).val.1.val * (m.linearEquiv hS x).val * (m.base g).val.1.inv := by
  rw [m.linearEquiv_val hS (adjoint G F g x), m.linearEquiv_val hS x,
    adjoint_val G g x, m.dual.map_mul, m.dual.map_mul, m.dual.map_inv, m.constant]
  let a := (m.base g).val.1
  let q := σ.pointsMap (TrivSqZeroExt.inlAlgHom k S S)
  let z := E (m.dual x.toMul.val).val.1.val
  change (E ((q (m.base g)).val.1.val * (m.dual x.toMul.val).val.1.val *
    (q (m.base g)).val.1.inv)).snd = a.val * z.snd * a.inv
  rw [_root_.map_mul, _root_.map_mul]
  have h (b : S ⊗[k] A) :
      E (changeCoefficients (TrivSqZeroExt.inlAlgHom k S S) b) = TrivSqZeroExt.inl b :=
    dualNumberTensor_inl b
  change (E (changeCoefficients (TrivSqZeroExt.inlAlgHom k S S) a.val) * z *
    E (changeCoefficients (TrivSqZeroExt.inlAlgHom k S S) a.inv)).snd = _
  rw [h, h]
  simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, mul_zero, zero_mul, add_zero, zero_add]

end TangentPointModel

namespace SchemeModel

variable {I : Type u} [Fintype I] (b : Module.Basis I k A) (σ : AlgebraInvolution k A)

/-- The represented similitude group has its canonical tangent point comparison. -/
def tangentPointModel (F : Type u) [Field F] [Algebra k F] :
    TangentPointModel (groupScheme b σ) σ F F where
  base := affinePointsEquiv b σ (CommAlgCat.of k F)
  dual := affinePointsEquiv b σ (CommAlgCat.of k (DualNumber F))
  reduction p :=
    (affinePointsEquiv_naturality b σ (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k F F)) p).symm
  constant g :=
    affinePointsEquiv_naturality b σ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k F F)) g
  scale c p :=
    affinePointsEquiv_naturality b σ
      (CommAlgCat.ofHom
        (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of k) c)) p

end SchemeModel

end Langlands.Shimura.AlgebraInvolution
