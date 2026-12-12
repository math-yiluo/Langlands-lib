import Langlands.Algebra.PushoutTensorNormSurjectivity
import Langlands.GroupScheme.Torus.WeilRestrictionSeparableNorm

/-! # Proof of surjectivity of the split determinant norm -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Algebra

universe u

variable {k K M P E S : Type u}
  [Field k] [Field K] [Field M] [Field P] [Field E] [CommRing S]
  [Algebra k K] [Algebra k M] [Algebra k P] [Algebra K P] [Algebra M P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsPushout k M K P]
  [Algebra k E] [Algebra E S] [Algebra k S] [Algebra K S]
  [IsScalarTower k E S] [IsScalarTower k K S]

private def pushoutCoefficientEquiv : S ⊗[k] M ≃ₐ[S] S ⊗[K] P :=
  let e := (Algebra.IsPushout.cancelBaseChangeAlg k M K P S).symm
  { (Algebra.TensorProduct.comm k S M).toRingEquiv.trans
      (e.toRingEquiv.trans (Algebra.TensorProduct.comm K P S).toRingEquiv) with
    commutes' := fun s => by
      change (Algebra.TensorProduct.comm K P S) (e ((Algebra.TensorProduct.comm k S M)
        (s ⊗ₜ[k] (1 : M)))) = s ⊗ₜ[K] (1 : P)
      rw [Algebra.TensorProduct.comm_tmul, Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul,
        map_one, Algebra.TensorProduct.comm_tmul] }

variable (k K M P E S) [FiniteDimensional k M] [Algebra.IsSeparable k M] [FiniteDimensional K P]

/-- Splitting the original field factor makes the determinant norm surjective. -/
theorem pushoutTensorNormSurjective : PushoutTensorNormSurjective k K M P E S := by
  classical
  intro hsplit hE a
  obtain ⟨τ⟩ := hE
  let I := M →ₐ[k] E
  let e₀ := GroupScheme.WeilGm.separableEmbeddingDecomposition k M E hsplit
  let e₁ := GroupScheme.WeilGm.normDecompositionEquiv k E M S I e₀
  let e : S ⊗[K] P ≃ₐ[S] (I → S) := (pushoutCoefficientEquiv (k := k) (M := M)).symm.trans e₁
  let e' := (Algebra.TensorProduct.comm K P S).toMulEquiv.trans e.toMulEquiv
  let w : I → Sˣ := Pi.mulSingle τ a
  let z : (I → S)ˣ :=
    Units.mkOfMulEqOne (fun i => (w i).val) (fun i => (w i).inv) (funext fun i => (w i).val_inv)
  let x := (Units.mapEquiv e').symm z
  refine ⟨x, Units.ext ?_⟩
  change tensorNorm K P S x.val = a.val
  have hnorm (y : P ⊗[K] S) : tensorNorm K P S y = ∏ i : I, e' y i :=
    tensorNorm_eq_prod e y
  have hz : Units.mapEquiv e' x = z := (Units.mapEquiv e').apply_symm_apply z
  have hx : e' x.val = z.val := by
    change (Units.mapEquiv e' x).val = z.val
    rw [hz]
  rw [hnorm, hx]
  change ∏ i : I, Units.coeHom S (w i) = Units.coeHom S a
  rw [← map_prod (Units.coeHom S)]
  simp [w, Finset.prod_pi_mulSingle']

end Langlands.Algebra
