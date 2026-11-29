import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-! # Homogeneous pieces of the exterior algebra of a product -/

noncomputable section

open scoped DirectSum TensorProduct

namespace Langlands.LinearAlgebra.ExteriorPower

variable (R M N : Type*) [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Apply an invertible linear map to each slot of an exterior power. -/
def mapEquiv (n : ℕ) (e : M ≃ₗ[R] N) : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, e.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, e.symm_comp, exteriorPower.map_id])

@[simp]
lemma mapEquiv_apply (n : ℕ) (e : M ≃ₗ[R] N) (x : ⋀[R]^n M) :
    mapEquiv R M N n e x = exteriorPower.map n e.toLinearMap x := rfl

/-- Ordered exterior multiplication of a form from each factor of a product. -/
def factorWedge (p q : ℕ) :
    (⋀[R]^p M) ⊗[R] (⋀[R]^q N) →ₗ[R] ⋀[R]^(p + q) (M × N) :=
  TensorProduct.lift ((exteriorPower.wedge R (M × N) p q).compl₁₂
    (exteriorPower.map p (LinearMap.inl R M N))
    (exteriorPower.map q (LinearMap.inr R M N)))

@[simp]
lemma factorWedge_tmul (p q : ℕ) (x : ⋀[R]^p M) (y : ⋀[R]^q N) :
    factorWedge R M N p q (x ⊗ₜ[R] y) =
      exteriorPower.wedge R (M × N) p q
        (exteriorPower.map p (LinearMap.inl R M N) x)
        (exteriorPower.map q (LinearMap.inr R M N) y) := by
  simp [factorWedge]

private abbrev tensorPiece (b : ℕ × ℕ) :=
  (⋀[R]^b.1 M) ⊗[R] (⋀[R]^b.2 N)

private def totalDegree (b : ℕ × ℕ) : ℕ := b.1 + b.2

/-- The pairs indexing the exterior tensors of total degree `n`. -/
abbrev Bidegree (n : ℕ) := { b : ℕ × ℕ // b.1 + b.2 = n }

/-- The direct sum of exterior tensors of bidegrees with sum `n`. -/
abbrev ProductPieces (n : ℕ) :=
  ⨁ b : Bidegree n, (⋀[R]^b.1.1 M) ⊗[R] (⋀[R]^b.1.2 N)

private def toProductPower (n : ℕ) : ProductPieces R M N n →ₗ[R] ⋀[R]^n (M × N) :=
  DirectSum.toModule R _ _ fun b => by
    obtain ⟨⟨p, q⟩, h⟩ := b
    change p + q = n at h
    subst n
    exact factorWedge R M N p q

private def groupByDegree :
    (⨁ b : ℕ × ℕ, tensorPiece R M N b) ≃ₗ[R] ⨁ n : ℕ, ProductPieces R M N n where
  __ := DirectSum.sigmaFiberAddEquiv totalDegree
  map_smul' r x := by
    ext n b
    change (DirectSum.sigmaFiberAddEquiv totalDegree (r • x) n) b =
      (r • DirectSum.sigmaFiberAddEquiv totalDegree x n) b
    rw [DirectSum.sigmaFiberAddEquiv_apply_apply]
    change r • x b.1 = r • (DirectSum.sigmaFiberAddEquiv totalDegree x n) b
    rw [DirectSum.sigmaFiberAddEquiv_apply_apply]

private lemma groupByDegree_lof (p q : ℕ) (w : tensorPiece R M N (p, q)) :
    groupByDegree R M N (DirectSum.lof R _ (tensorPiece R M N) (p, q) w) =
      DirectSum.lof R _ (ProductPieces R M N) (p + q)
        (DirectSum.lof R (Bidegree (p + q)) (fun b => tensorPiece R M N b.1)
          ⟨(p, q), rfl⟩ w) :=
  DirectSum.sigmaFiberAddEquiv_of totalDegree (p, q) w

private def tensorDegrees :
    ((fun i : ℕ => ⋀[R]^i M) ᵍ⊗[R] (fun j : ℕ => ⋀[R]^j N)) ≃ₗ[R]
      ⨁ b : ℕ × ℕ, tensorPiece R M N b :=
  (GradedTensorProduct.auxEquiv R _ _).trans (TensorProduct.directSum R R _ _)

private lemma tensorDegrees_tmul (p q : ℕ) (x : ⋀[R]^p M) (y : ⋀[R]^q N) :
    tensorDegrees R M N
        ((x : ExteriorAlgebra R M) ᵍ⊗ₜ[R] (y : ExteriorAlgebra R N)) =
      DirectSum.lof R _ (tensorPiece R M N) (p, q) (x ⊗ₜ[R] y) := by
  simp only [tensorDegrees, LinearEquiv.trans_apply]
  rw [GradedTensorProduct.auxEquiv_tmul, DirectSum.decompose_coe, DirectSum.decompose_coe]
  rw [← DirectSum.lof_eq_of R ℕ (fun i => ⋀[R]^i M) p x,
    ← DirectSum.lof_eq_of R ℕ (fun i => ⋀[R]^i N) q y]
  exact TensorProduct.directSum_lof_tmul_lof R R
    (M₁ := fun i : ℕ => ⋀[R]^i M) (M₂ := fun j : ℕ => ⋀[R]^j N) p x q y

private def allDegrees :
    (⨁ b : ℕ × ℕ, tensorPiece R M N b) ≃ₗ[R] ⨁ n : ℕ, ⋀[R]^n (M × N) :=
  (tensorDegrees R M N).symm.trans
    ((ExteriorAlgebra.prodEquivTensor R M N).symm.toLinearEquiv.trans
      (DirectSum.decomposeLinearEquiv (fun n : ℕ => ⋀[R]^n (M × N))))

private lemma allDegrees_lof_tmul (p q : ℕ) (x : ⋀[R]^p M) (y : ⋀[R]^q N) :
    allDegrees R M N (DirectSum.lof R _ (tensorPiece R M N) (p, q) (x ⊗ₜ[R] y)) =
      DirectSum.lof R _ (fun n : ℕ => ⋀[R]^n (M × N)) (p + q)
        (factorWedge R M N p q (x ⊗ₜ[R] y)) := by
  rw [← tensorDegrees_tmul R M N]
  simp only [allDegrees, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    AlgEquiv.toLinearEquiv_apply, ExteriorAlgebra.prodEquivTensor_symm_tmul, factorWedge_tmul]
  rw [← DirectSum.decomposeLinearEquiv_apply_coe]
  apply congrArg (DirectSum.decomposeLinearEquiv (fun n : ℕ => ⋀[R]^n (M × N)))
  change ExteriorAlgebra.map (LinearMap.inl R M N) x.1 *
      ExteriorAlgebra.map (LinearMap.inr R M N) y.1 =
    (exteriorPower.map p (LinearMap.inl R M N) x : ExteriorAlgebra R (M × N)) *
      (exteriorPower.map q (LinearMap.inr R M N) y : ExteriorAlgebra R (M × N))
  rw [exteriorPower.coe_map, exteriorPower.coe_map]

private lemma lmap_toProductPower_comp_groupByDegree :
    (DirectSum.lmap (toProductPower R M N)).comp (groupByDegree R M N).toLinearMap =
      (allDegrees R M N).toLinearMap := by
  apply DirectSum.linearMap_ext
  rintro ⟨p, q⟩
  apply TensorProduct.ext'
  intro x y
  let w := DirectSum.lof R _ (tensorPiece R M N) (p, q) (x ⊗ₜ[R] y)
  change DirectSum.lmap (toProductPower R M N) (groupByDegree R M N w) =
    allDegrees R M N w
  dsimp only [w]
  rw [groupByDegree_lof, DirectSum.lmap_lof, allDegrees_lof_tmul]
  apply congrArg (DirectSum.lof R ℕ (fun n => ⋀[R]^n (M × N)) (p + q))
  exact DirectSum.toModule_lof _ _ _

private lemma toProductPower_bijective (n : ℕ) :
    Function.Bijective (toProductPower R M N n) := by
  have h : DirectSum.lmap (toProductPower R M N) =
      ((groupByDegree R M N).symm.trans (allDegrees R M N)).toLinearMap := by
    exact ((groupByDegree R M N).eq_comp_toLinearMap_symm _ _).mpr
      (lmap_toProductPower_comp_groupByDegree R M N)
  have hb : Function.Bijective (DirectSum.lmap (toProductPower R M N)) :=
    h ▸ LinearEquiv.bijective _
  exact ⟨((DirectSum.lmap_injective _).mp hb.injective) n,
    ((DirectSum.lmap_surjective _).mp hb.surjective) n⟩

/-- The degree-`n` exterior power on a product is the sum of the two-factor
exterior tensors of total degree `n`. -/
def productEquiv (n : ℕ) : ProductPieces R M N n ≃ₗ[R] ⋀[R]^n (M × N) :=
  LinearEquiv.ofBijective (toProductPower R M N n) (toProductPower_bijective R M N n)

@[simp]
lemma productEquiv_lof (p q : ℕ) (x : (⋀[R]^p M) ⊗[R] (⋀[R]^q N)) :
    productEquiv R M N (p + q)
        (DirectSum.lof R (Bidegree (p + q))
          (fun b => (⋀[R]^b.1.1 M) ⊗[R] (⋀[R]^b.1.2 N)) ⟨(p, q), rfl⟩ x) =
      factorWedge R M N p q x :=
  DirectSum.toModule_lof _ _ _

end Langlands.LinearAlgebra.ExteriorPower
