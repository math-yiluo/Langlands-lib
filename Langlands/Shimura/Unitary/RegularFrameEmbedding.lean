import Langlands.Shimura.Unitary.PlaceTensorEmbedding
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Extracting right multiplication from the regular representation -/

noncomputable section
open scoped TensorProduct NumberField
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Langlands.Shimura.PlaceTensor

variable {F L S A V : Type} [Field F] [Field L] [Algebra F L]
    [CommRing S] [Algebra F S] [Ring A] [Algebra F A]
    [AddCommGroup V] [Module L V] [Module F V] [IsScalarTower F L V]

/-- A frame for a regular left action and a commuting action by a commutative algebra. -/
structure RegularFrame (a : A →ₐ[F] Module.End L V) (b : S →ₐ[F] Module.End L V) where
  frame : L ⊗[F] A ≃ₗ[L] V
  left : ∀ x y, a x (frame y) = frame ((1 ⊗ₜ[F] x) * y)
  commute : ∀ s x, Commute (b s) (a x)

namespace RegularFrame
variable {a : A →ₐ[F] Module.End L V} {b : S →ₐ[F] Module.End L V} (e : RegularFrame a b)

/-- The right multiplier of the operator given by `s`. -/
def value (s : S) : L ⊗[F] A := e.frame.symm (b s (e.frame 1))

theorem right (s : S) (y : L ⊗[F] A) : b s (e.frame y) = e.frame (y * e.value s) := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add,map_add,hy,hz,add_mul,map_add]
  | tmul l x =>
    have hx : b s (e.frame (1 ⊗ₜ[F] x)) = e.frame ((1 ⊗ₜ[F] x) * e.value s) := by
      have hc : b s (a x (e.frame 1)) = a x (b s (e.frame 1)) :=
        DFunLike.congr_fun (e.commute s x).eq (e.frame 1)
      rw [e.left,mul_one] at hc
      rw [hc,← e.left,value,e.frame.apply_symm_apply]
    rw [show l ⊗ₜ[F] x = l • ((1 : L) ⊗ₜ[F] x) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
      map_smul,map_smul,hx,smul_mul_assoc,map_smul]

/-- Evaluation at the framed unit as an algebra homomorphism. -/
def rightHom : S →ₐ[F] L ⊗[F] A where
  toFun := e.value
  map_zero' := by simp [value]
  map_add' x y := by simp [value]
  map_one' := by simp [value]
  map_mul' x y := by
    change e.frame.symm (b (x*y) (e.frame 1)) = _
    rw [mul_comm x y,map_mul,Module.End.mul_apply,e.right x,e.right y,one_mul,
      e.frame.symm_apply_apply]
  commutes' r := by
    apply e.frame.injective
    change e.frame (e.frame.symm (b _ _)) = _
    rw [e.frame.apply_symm_apply,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    simp [← IsScalarTower.algebraMap_smul L]

/-- Scalar extension of the right multiplication algebra. -/
def rightExtension : L ⊗[F] S →ₐ[L] L ⊗[F] A :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) e.rightHom
    (fun x y => Algebra.commutes x (e.rightHom y))

theorem rightExtension_tmul (l : L) (s : S) : e.rightExtension (l ⊗ₜ[F] s) = l • e.value s := by
  erw [rightExtension,Algebra.TensorProduct.lift_tmul]
  exact (Algebra.smul_def l _).symm

theorem rightExtension_apply (z : L ⊗[F] S) (x : L ⊗[F] A) :
    (b.toLinearMap.liftBaseChange L z) (e.frame x) = e.frame (x * e.rightExtension z) := by
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add,LinearMap.add_apply,hy,hz,map_add,mul_add,map_add]
  | tmul l s =>
    rw [LinearMap.liftBaseChange_tmul,LinearMap.smul_apply,AlgHom.toLinearMap_apply,e.right,
      rightExtension_tmul,mul_smul_comm,map_smul]

theorem rightExtension_injective (hb : Function.Injective (b.toLinearMap.liftBaseChange L)) :
    Function.Injective e.rightExtension := by
  intro x y he
  apply hb
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := e.frame.surjective v
  rw [rightExtension_apply e,rightExtension_apply e,he]

section Completion

variable [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
  [Algebra K S] [IsScalarTower F K S] [Algebra K A] [IsScalarTower F K A]
  {𝔭 : HeightOneSpectrum (𝓞 F)} (i : 𝔭.adicCompletion F ≃ₐ[F] L)
  (hc : ∀ k : K, b (algebraMap K S k) = a (algebraMap K A k))

local notation "C" => 𝔭.adicCompletion F
local notation "ext[" M "]" => Algebra.TensorProduct.congr i (AlgEquiv.refl : M ≃ₐ[F] M)

/-- Transport the algebra map of right multipliers along a completion identification. -/
def centerMap : CenterMap 𝔭 K S A where
  hom :=
    { toRingHom := (ext[A]).symm.toRingEquiv.toRingHom.comp
        (e.rightExtension.toRingHom.comp (ext[S]).toRingEquiv.toRingHom)
      commutes' := fun x => by
        change (ext[A]).symm (e.rightExtension ((ext[S]) (algebraMap C (C ⊗[F] S) x))) = _
        apply (ext[A]).injective
        rw [AlgEquiv.apply_symm_apply,Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.congr_apply,
          Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul]
        exact e.rightExtension.commutes (i x) }
  center k := by
    change (ext[A]).symm (e.rightExtension ((ext[S]) (1 ⊗ₜ[F] algebraMap K S k))) = _
    apply (ext[A]).injective
    rw [AlgEquiv.apply_symm_apply,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul,map_one,rightExtension_tmul,one_smul]
    change e.value (algebraMap K S k) = (1 : L) ⊗ₜ[F] algebraMap K A k
    rw [value,hc,e.left,mul_one,LinearEquiv.symm_apply_apply]

include hc

theorem centerMap_injective (hb : Function.Injective (b.toLinearMap.liftBaseChange L)) :
    Function.Injective (e.centerMap i hc).hom :=
  (ext[A]).symm.injective.comp ((e.rightExtension_injective hb).comp (ext[S]).injective)

theorem centerMap_eq (s : S) (x : C ⊗[F] A) (hx : b s (e.frame 1) = e.frame ((ext[A]) x)) :
    (e.centerMap i hc).hom (1 ⊗ₜ[F] s) = x := by
  change (ext[A]).symm (e.rightExtension ((ext[S]) (1 ⊗ₜ[F] s))) = x
  apply (ext[A]).injective
  rw [AlgEquiv.apply_symm_apply,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul,
    map_one,rightExtension_tmul,one_smul]
  change e.value s = _
  rw [value,hx,e.frame.symm_apply_apply]

end Completion
end RegularFrame
end Langlands.Shimura.PlaceTensor
