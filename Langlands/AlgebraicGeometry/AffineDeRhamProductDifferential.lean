import Langlands.AlgebraicGeometry.AffineDeRhamExteriorDifferential

/-! # The differential in the affine de Rham product comparison -/

noncomputable section

universe u

open scoped TensorProduct

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms

open Langlands.Algebra KaehlerDifferential

/-- Transport homogeneous forms along an equality of degrees. -/
def exteriorDegreeEquiv (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    {n m : ℕ} (h : n = m) : ExteriorForms R A n ≃ₗ[R] ExteriorForms R A m := by
  subst m
  exact LinearEquiv.refl R _

@[simp]
lemma coe_exteriorDegreeEquiv {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {n m : ℕ} (h : n = m) (x : ExteriorForms R A n) :
    (exteriorDegreeEquiv R A h x : ExteriorAlgebra A Ω[A⁄R]) = x := by
  subst m
  rfl

variable (R A B P : Type u) [CommRing R] [CommRing A] [CommRing B] [CommRing P]
  [Algebra R A] [Algebra R B] [Algebra R P] [Algebra A P] [Algebra B P]
  [IsScalarTower R A P] [IsScalarTower R B P]
  [Algebra.IsPushout R A B P]

/-- A linear map on a tensor of two exterior powers is determined by
its values on tensors of scaled differential monomials. -/
lemma tensorForm_ext (p q : ℕ) {E : Type u} [AddCommGroup E] [Module R E]
    {f g : ExteriorForms R A p ⊗[R] ExteriorForms R B q →ₗ[R] E}
    (h : ∀ (a₀ : A) (a : Fin p → A) (b₀ : B) (b : Fin q → B),
      f ((a₀ • differentialMonomial R A p a) ⊗ₜ[R] (b₀ • differentialMonomial R B q b)) =
      g ((a₀ • differentialMonomial R A p a) ⊗ₜ[R] (b₀ • differentialMonomial R B q b))) :
    f = g := by
  apply TensorProduct.ext
  apply LinearMap.ext_on_range (scaledDifferentialMonomial_span R A p)
  rintro ⟨a₀, a⟩
  apply LinearMap.ext_on_range (scaledDifferentialMonomial_span R B q)
  rintro ⟨b₀, b⟩
  exact h a₀ a b₀ b

/-- The exterior product of monomials concatenates the pulled-back functions. -/
lemma exteriorFormProduct_monomials (p q : ℕ) (a : Fin p → A) (b : Fin q → B) :
    exteriorFormProduct R A B P p q
      (differentialMonomial R A p a ⊗ₜ[R] differentialMonomial R B q b) =
      differentialMonomial R P (p + q)
        (Fin.append (algebraMap A P ∘ a) (algebraMap B P ∘ b)) := by
  rw [exteriorFormProduct_ιMulti_D]
  apply congrArg (exteriorPower.ιMulti P (p + q))
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Function.comp_apply]
  · simp only [Fin.append_right, Function.comp_apply]

private lemma coe_exteriorFormProduct_monomials (p q : ℕ) (a : Fin p → A) (b : Fin q → B) :
    (exteriorFormProduct R A B P p q
      (differentialMonomial R A p a ⊗ₜ[R] differentialMonomial R B q b) :
        ExteriorAlgebra P Ω[P⁄R]) =
      ExteriorAlgebra.ιMulti P p (fun i => D R P (algebraMap A P (a i))) *
        ExteriorAlgebra.ιMulti P q (fun i => D R P (algebraMap B P (b i))) := by
  rw [exteriorFormProduct_ιMulti_D]
  exact (ExteriorAlgebra.ιMulti_mul_ιMulti _ _).symm

private lemma ι_mul_ιMulti_sign (p : ℕ) (z : Ω[P⁄R]) (v : Fin p → Ω[P⁄R]) :
    ExteriorAlgebra.ι P z * ExteriorAlgebra.ιMulti P p v =
      (-1 : R) ^ p • (ExteriorAlgebra.ιMulti P p v * ExteriorAlgebra.ι P z) := by
  rw [ExteriorAlgebra.ι_mul_ιMulti_anticomm, Units.smul_def, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

private abbrev formInExterior (n : ℕ) :
    ExteriorForms R P n →ₗ[R] ExteriorAlgebra P Ω[P⁄R] :=
  (Submodule.subtype (ExteriorForms R P n)).restrictScalars R

private abbrev exteriorProductInExterior (p q : ℕ) :
    ExteriorForms R A p ⊗[R] ExteriorForms R B q →ₗ[R] ExteriorAlgebra P Ω[P⁄R] :=
  (formInExterior R P (p + q)).comp (exteriorFormProduct R A B P p q)

/-- In total degree at most two the exterior product intertwines the exterior
differential with the tensor differential `d ⊗ 1 + (-1)^p 1 ⊗ d`.
The target is the exterior algebra, where the two degree shifts coincide. -/
theorem dExterior_exteriorFormProduct (p q : ℕ) (hpq : p + q ≤ 2) :
    (formInExterior R P (p + q + 1)).comp
        ((dExterior R P (p + q) hpq).comp (exteriorFormProduct R A B P p q)) =
      (exteriorProductInExterior R A B P (p + 1) q).comp
          (TensorProduct.map (dExterior R A p (by omega)) LinearMap.id) +
        (-1 : R) ^ p • (exteriorProductInExterior R A B P p (q + 1)).comp
          (TensorProduct.map LinearMap.id (dExterior R B q (by omega))) := by
  apply tensorForm_ext R A B p q
  intro a₀ a b₀ b
  simp only [formInExterior, exteriorProductInExterior, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Submodule.coe_subtype, LinearMap.add_apply,
    LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  rw [exteriorFormProduct_smul_tmul_smul, exteriorFormProduct_monomials,
    coe_dExterior_smul_monomial, dExterior_smul_monomial, dExterior_smul_monomial]
  have leftTerm := exteriorFormProduct_smul_tmul_smul R A B P (p + 1) q 1 b₀
    (differentialMonomial R A (p + 1) (Fin.cons a₀ a)) (differentialMonomial R B q b)
  have rightTerm := exteriorFormProduct_smul_tmul_smul R A B P p (q + 1) a₀ 1
    (differentialMonomial R A p a) (differentialMonomial R B (q + 1) (Fin.cons b₀ b))
  simp only [one_smul, map_one, one_mul, mul_one] at leftTerm rightTerm
  rw [leftTerm, rightTerm]
  simp only [Submodule.coe_smul, coe_exteriorFormProduct_monomials,
    ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero, Matrix.vecTail, Function.comp_def,
    Fin.cons_succ]
  have he : (fun i => D R P (Fin.append (fun j => algebraMap A P (a j))
      (fun j => algebraMap B P (b j)) i)) =
      Fin.append (fun i => D R P (algebraMap A P (a i)))
        (fun i => D R P (algebraMap B P (b i))) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  rw [he, ← ExteriorAlgebra.ιMulti_mul_ιMulti, Derivation.leibniz, map_add, map_smul,
    map_smul, add_mul, smul_mul_assoc, smul_mul_assoc]
  rw [add_comm]
  congr 1
  · rw [mul_assoc]
  · rw [← mul_assoc, ι_mul_ιMulti_sign R P p, smul_mul_assoc, mul_assoc, smul_comm]

/-- The homogeneous Leibniz identity in degree `p + q + 1`. -/
lemma dExterior_exteriorFormProduct_tmul (p q : ℕ) (hpq : p + q ≤ 2)
    (x : ExteriorForms R A p) (y : ExteriorForms R B q) :
    dExterior R P (p + q) hpq (exteriorFormProduct R A B P p q (x ⊗ₜ[R] y)) =
      exteriorDegreeEquiv R P (Nat.succ_add p q)
        (exteriorFormProduct R A B P (p + 1) q (dExterior R A p (by omega) x ⊗ₜ[R] y)) +
      (-1 : R) ^ p • exteriorFormProduct R A B P p (q + 1) (x ⊗ₜ[R] dExterior R B q (by omega) y) := by
  apply Subtype.ext
  have h := LinearMap.congr_fun (dExterior_exteriorFormProduct R A B P p q hpq) (x ⊗ₜ[R] y)
  have hs (z : ExteriorForms R P (p + q + 1)) :
      (↑((-1 : R) ^ p • z) : ExteriorAlgebra P Ω[P⁄R]) =
        (-1 : R) ^ p • (z : ExteriorAlgebra P Ω[P⁄R]) :=
    (formInExterior R P (p + q + 1)).map_smul _ z
  simpa only [formInExterior, exteriorProductInExterior, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.restrictScalars_apply,
    Submodule.coe_subtype, Submodule.coe_add, hs, coe_exteriorDegreeEquiv] using h

end Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms
