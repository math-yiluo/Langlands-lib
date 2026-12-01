import Langlands.AlgebraicGeometry.AffineDeRhamExteriorPullback
import Langlands.AlgebraicGeometry.AffineDeRhamProductDifferential

/-! # Naturality of the affine product comparison for exterior forms -/

noncomputable section

universe u

open scoped TensorProduct

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms

open Langlands.Algebra

variable {R A B P A' B' P' : Type u}
  [CommRing R] [CommRing A] [CommRing B] [CommRing P] [CommRing A'] [CommRing B'] [CommRing P']
  [Algebra R A] [Algebra R B] [Algebra R P] [Algebra A P] [Algebra B P]
  [Algebra R A'] [Algebra R B'] [Algebra R P'] [Algebra A' P'] [Algebra B' P']
  [IsScalarTower R A P] [IsScalarTower R B P] [IsScalarTower R A' P'] [IsScalarTower R B' P']
  [Algebra.IsPushout R A B P] [Algebra.IsPushout R A' B' P']

/-- Exterior products of forms commute with pullback along a map of
commutative algebra pushout diagrams. -/
theorem exteriorFormProduct_natural (p q : ℕ)
    (fA : A →ₐ[R] A') (fB : B →ₐ[R] B') (f : P →ₐ[R] P')
    (hA : ∀ a, f (algebraMap A P a) = algebraMap A' P' (fA a))
    (hB : ∀ b, f (algebraMap B P b) = algebraMap B' P' (fB b)) :
    (mapExteriorLinear f (p + q)).comp (exteriorFormProduct R A B P p q) =
      (exteriorFormProduct R A' B' P' p q).comp
        (TensorProduct.map (mapExteriorLinear fA p) (mapExteriorLinear fB q)) := by
  apply tensorForm_ext R A B p q
  intro a₀ a b₀ b
  simp only [LinearMap.comp_apply, mapExteriorLinear_apply, TensorProduct.map_tmul]
  rw [exteriorFormProduct_smul_tmul_smul, exteriorFormProduct_monomials,
    mapExterior_smul_monomial, mapExterior_smul_monomial, mapExterior_smul_monomial,
    exteriorFormProduct_smul_tmul_smul, exteriorFormProduct_monomials, map_mul, hA, hB]
  have h : f ∘ Fin.append (algebraMap A P ∘ a) (algebraMap B P ∘ b) =
      Fin.append (algebraMap A' P' ∘ (fA ∘ a)) (algebraMap B' P' ∘ (fB ∘ b)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.append_left, hA]
    · simp only [Function.comp_apply, Fin.append_right, hB]
  rw [h]

/-- After pullback from the algebra pushout, the exterior product is
multiplication of the two pulled-back forms in the exterior algebra. -/
theorem coe_mapExterior_exteriorFormProduct {C : Type u} [CommRing C] [Algebra R C]
    (g : P →ₐ[R] C) (p q : ℕ) (x : ExteriorForms R A p) (y : ExteriorForms R B q) :
    (mapExterior g (p + q) (exteriorFormProduct R A B P p q (x ⊗ₜ[R] y)) :
        ExteriorAlgebra C Ω[C⁄R]) =
      (mapExterior (g.comp (IsScalarTower.toAlgHom R A P)) p x : ExteriorAlgebra C Ω[C⁄R]) *
        (mapExterior (g.comp (IsScalarTower.toAlgHom R B P)) q y : ExteriorAlgebra C Ω[C⁄R]) := by
  let E := ExteriorAlgebra C Ω[C⁄R]
  let coeForm (n : ℕ) : ExteriorForms R C n →ₗ[R] E :=
    (Submodule.subtype (ExteriorForms R C n)).restrictScalars R
  let a := g.comp (IsScalarTower.toAlgHom R A P)
  let b := g.comp (IsScalarTower.toAlgHom R B P)
  let F := (coeForm (p + q)).comp
    ((mapExteriorLinear g (p + q)).comp (exteriorFormProduct R A B P p q))
  let G := (LinearMap.mul' R E).comp (TensorProduct.map
    ((coeForm p).comp (mapExteriorLinear a p)) ((coeForm q).comp (mapExteriorLinear b q)))
  have h : F = G := by
    apply tensorForm_ext R A B p q
    intro s u t v
    simp only [F, G, coeForm, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.coe_subtype, TensorProduct.map_tmul, LinearMap.mul'_apply, mapExteriorLinear_apply]
    rw [exteriorFormProduct_smul_tmul_smul, exteriorFormProduct_monomials,
      mapExterior_smul_monomial, mapExterior_smul_monomial, mapExterior_smul_monomial,
      Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul, map_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    have hcat : g ∘ Fin.append (algebraMap A P ∘ u) (algebraMap B P ∘ v) =
        Fin.append (a ∘ u) (b ∘ v) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Function.comp_apply, Fin.append_left]
        rfl
      · simp only [Function.comp_apply, Fin.append_right]
        rfl
    rw [hcat]
    change _ • ExteriorAlgebra.ιMulti C (p + q) _ =
      _ • (ExteriorAlgebra.ιMulti C p _ * ExteriorAlgebra.ιMulti C q _)
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    apply congrArg (fun w => (a s * b t) • ExteriorAlgebra.ιMulti C (p + q) w)
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  exact LinearMap.congr_fun h (x ⊗ₜ[R] y)

end Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms
