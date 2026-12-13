import Langlands.GroupScheme.Examples.QuasiSplitUnitarySplitting
import Langlands.ClassFieldTheory.Global.QuadraticTensorUnitConjugation
import Langlands.BaseChange.Unitary.SimilitudeCyclicNormResolution

/-! # A natural section of the split quadratic norm on units -/

noncomputable section

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

open Langlands.GroupScheme.QuasiSplitUnitary (tensorSplit tensorSplit_tmul)
open Langlands.GroupScheme.SU3Root (conjugation conjugation_ne_one)
open Langlands.ClassFieldTheory.Global.TensorUnitShapiro Langlands.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K P S T : Type} [Field K] [Field P] [Algebra K P]
  [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private def splitPair (e : P →ₐ[K] S) : P ⊗[K] S ≃+* S × S :=
  let : Algebra P S := e.toRingHom.toAlgebra
  let : IsScalarTower K P S := IsScalarTower.of_algHom e
  (tensorSplit S (conjugation K P) (conjugation_ne_one K P)).toRingEquiv

private theorem splitPair_tmul (e : P →ₐ[K] S) (p : P) (x : S) :
    splitPair e (p ⊗ₜ[K] x) = (x * e p, x * e (conjugation K P p)) := by
  let : Algebra P S := e.toRingHom.toAlgebra
  let : IsScalarTower K P S := IsScalarTower.of_algHom e
  exact tensorSplit_tmul S (conjugation K P) (conjugation_ne_one K P) p x

private theorem splitPair_conj (e : P →ₐ[K] S) (x : P ⊗[K] S) :
    splitPair e (quadraticTensorConjugation x) = (splitPair e x).swap := by
  induction x using TensorProduct.inductionOn with
  | tmul p y =>
    rw [quadraticTensorConjugation_tmul, splitPair_tmul, splitPair_tmul,
      Langlands.GroupScheme.QuasiSplitUnitary.conjugation_involutive]
    rfl
  | add x y hx hy => simp [hx, hy]

private theorem splitPair_map (e : P →ₐ[K] S) (f : S →ₐ[K] T) (x : P ⊗[K] S) :
    splitPair (f.comp e) (Algebra.TensorProduct.lTensor (S := P) P f x) =
      (f (splitPair e x).1, f (splitPair e x).2) := by
  induction x using TensorProduct.inductionOn with
  | tmul p y =>
    change splitPair _ (p ⊗ₜ[K] f y) = _
    simp [splitPair_tmul]
  | add x y hx hy => simp [hx, hy]

/-- The unit with split coordinates `(x,1)`. -/
def splitNormSection (e : P →ₐ[K] S) : Sˣ →* (P ⊗[K] S)ˣ :=
  Units.map ((splitPair e).symm.toMonoidHom.comp ((MonoidHom.id S).prod 1))

private theorem splitNormSection_pair (e : P →ₐ[K] S) (x : Sˣ) :
    splitPair e (splitNormSection e x).val = (x.val, 1) :=
  (splitPair e).apply_symm_apply _

theorem tensorNormUnits_splitNormSection [FiniteDimensional K P] (e : P →ₐ[K] S) (x : Sˣ) :
    tensorNormUnits K P S (splitNormSection e x) = x := by
  apply Units.ext
  apply Algebra.TensorProduct.includeRight_injective (A := P) (algebraMap K P).injective
  change (Algebra.TensorProduct.includeRight : S →ₐ[K] P ⊗[K] S)
    (tensorNorm K P S (splitNormSection e x).val) = (1 : P) ⊗ₜ[K] x.val
  apply (splitPair e).injective
  rw [includeRight_tensorNorm_quadratic, map_mul, splitPair_conj, splitNormSection_pair, splitPair_tmul]
  simp

theorem splitNormSection_map (e : P →ₐ[K] S) (f : S →ₐ[K] T) (x : Sˣ) :
    Units.map (Algebra.TensorProduct.lTensor (S := P) P f).toMonoidHom (splitNormSection e x) =
      splitNormSection (f.comp e) (Units.map f.toMonoidHom x) := by
  apply Units.ext
  apply (splitPair (f.comp e)).injective
  change splitPair _ (Algebra.TensorProduct.lTensor (S := P) P f (splitNormSection e x).val) = _
  rw [splitPair_map, splitNormSection_pair, splitNormSection_pair, map_one]
  rfl

end Langlands.BaseChange.Unitary.SimilitudeTorus
