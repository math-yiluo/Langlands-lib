import Langlands.Representation.PolynomialRepresentation
import Langlands.Algebra.TensorAlgebraModule
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Invariant coefficients for two polynomial representations -/

open Function Langlands.Algebra.CanonicalReynolds MvPolynomial
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.PolynomialRepresentation

variable {k G V W ι κ : Type*} [Field k] [Group G] [AddCommGroup V] [AddCommGroup W]
  [Module k V] [Module k W]

variable (b : Module.Basis ι k V) (c : Module.Basis κ k W)
  (ρ : Representation k G V) (σ : Representation k G W)

local notation "P" => MvPolynomial ι k
local notation "Q" => MvPolynomial κ k
local notation "R" => MvPolynomial (ι ⊕ κ) k
local notation "e" => MvPolynomial.tensorEquivSum k ι κ k

private theorem generator_prod_left (v : V) :
    generator (b.prod c) (v, 0) = rename Sum.inl (generator b v) := by
  have h : (generator (b.prod c)).comp (LinearMap.inl k V W) =
      (rename Sum.inl : P →ₐ[k] R).toLinearMap.comp (generator b) := b.ext fun i ↦ by
    change generator (b.prod c) (b i, 0) = (rename Sum.inl) (generator b (b i))
    have h : b.prod c (Sum.inl i) = (b i, 0) :=
      Prod.ext (b.prod_apply_inl_fst c i) (b.prod_apply_inl_snd c i)
    rw [← h, generator_basis, generator_basis, rename_X]
  exact DFunLike.congr_fun h v

private theorem generator_prod_right (w : W) :
    generator (b.prod c) (0, w) = rename Sum.inr (generator c w) := by
  have h : (generator (b.prod c)).comp (LinearMap.inr k V W) =
      (rename Sum.inr : Q →ₐ[k] R).toLinearMap.comp (generator c) := c.ext fun i ↦ by
    change generator (b.prod c) (0, c i) = (rename Sum.inr) (generator c (c i))
    have h : b.prod c (Sum.inr i) = (0, c i) :=
      Prod.ext (b.prod_apply_inr_fst c i) (b.prod_apply_inr_snd c i)
    rw [← h, generator_basis, generator_basis, rename_X]
  exact DFunLike.congr_fun h w

private theorem tensorEquivSum_tmul_one (p : P) : e (p ⊗ₜ[k] (1 : Q)) = rename Sum.inl p := by
  have h : (e).toAlgHom.comp (Algebra.TensorProduct.includeLeft : P →ₐ[k] P ⊗[k] Q) =
      rename Sum.inl := MvPolynomial.algHom_ext fun i ↦ by
    simp [Algebra.TensorProduct.includeLeft_apply]
  exact AlgHom.congr_fun h p

private theorem tensorEquivSum_one_tmul (q : Q) : e ((1 : P) ⊗ₜ[k] q) = rename Sum.inr q := by
  have h : (e).toAlgHom.comp (Algebra.TensorProduct.includeRight : Q →ₐ[k] P ⊗[k] Q) =
      rename Sum.inr := MvPolynomial.algHom_ext fun i ↦ by
    simp [Algebra.TensorProduct.includeRight_apply]
  exact AlgHom.congr_fun h q

/-- Polynomial substitution on the product representation corresponds to the
diagonal action on the tensor product of its two polynomial algebras. -/
theorem tensorEquivSum_induced (g : G) (a : P ⊗[k] Q) :
    e ((induced b ρ).tprod (induced c σ) g a) = induced (b.prod c) (ρ.prod σ) g (e a) := by
  let ψ := Algebra.TensorProduct.map (algebraMapAt b ρ g) (algebraMapAt c σ g)
  have hψ : ψ.toLinearMap = (induced b ρ).tprod (induced c σ) g := by
    apply TensorProduct.ext'
    intro p q
    simp only [ψ, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
      Representation.tprod_apply, TensorProduct.map_tmul, induced_apply]
  have h : ((e).toAlgHom.comp ψ).comp (e).symm.toAlgHom = algebraMapAt (b.prod c) (ρ.prod σ) g := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl i =>
      have he : (e).symm (X (Sum.inl i)) = X i ⊗ₜ[k] (1 : Q) :=
        (e).symm_apply_eq.mpr (by simp)
      change e (ψ ((e).symm (X (Sum.inl i)))) = _
      rw [he]
      simp only [ψ, Algebra.TensorProduct.map_tmul, map_one, tensorEquivSum_tmul_one,
        algebraMapAt, aeval_X]
      have hb : b.prod c (Sum.inl i) = (b i, 0) :=
        Prod.ext (b.prod_apply_inl_fst c i) (b.prod_apply_inl_snd c i)
      rw [hb]
      change _ = generator (b.prod c) (ρ g (b i), σ g 0)
      rw [map_zero, generator_prod_left]
    | inr i =>
      have he : (e).symm (X (Sum.inr i)) = (1 : P) ⊗ₜ[k] X i :=
        (e).symm_apply_eq.mpr (by simp)
      change e (ψ ((e).symm (X (Sum.inr i)))) = _
      rw [he]
      simp only [ψ, Algebra.TensorProduct.map_tmul, map_one, tensorEquivSum_one_tmul,
        algebraMapAt, aeval_X]
      have hc : b.prod c (Sum.inr i) = (0, c i) :=
        Prod.ext (b.prod_apply_inr_fst c i) (b.prod_apply_inr_snd c i)
      rw [hc]
      change _ = generator (b.prod c) (ρ g 0, σ g (c i))
      rw [map_zero, generator_prod_right]
  have ha : e (ψ a) = algebraMapAt (b.prod c) (ρ.prod σ) g (e a) := by
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
      using AlgHom.congr_fun h (e a)
  change e ((induced b ρ).tprod (induced c σ) g a) = _
  rw [← hψ]
  exact ha

/-- The diagonal action on the tensor product of the polynomial algebras is multiplicative. -/
theorem tensorInduced_multiplicative :
    IsMultiplicative ((induced b ρ).tprod (induced c σ)) :=
  TensorAlgebraModule.tprod_multiplicative _ _ (induced_multiplicative b ρ) (induced_multiplicative c σ)

/-- The diagonal invariant subalgebra of two polynomial algebras. -/
noncomputable def tensorInvariantSubalgebra : Subalgebra k (P ⊗[k] Q) :=
  invariantSubalgebra (tensorInduced_multiplicative b c ρ σ)

section Complex

variable {U Z : Type*} [AddCommGroup U] [AddCommGroup Z] [Module ℂ U] [Module ℂ Z]
  [Fintype ι] [Fintype κ] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (bU : Module.Basis ι ℂ U) (bZ : Module.Basis κ ℂ Z)
  (τ : Representation ℂ G U) (υ : Representation ℂ G Z)
  (hU : ∀ (v : U) (l : U →ₗ[ℂ] ℂ), Continuous fun g ↦ l (τ g v))
  (hZ : ∀ (v : Z) (l : Z →ₗ[ℂ] ℂ), Continuous fun g ↦ l (υ g v))

local notation "D" => MvPolynomial ι ℂ
local notation "E" => MvPolynomial κ ℂ
local notation "C" => MvPolynomial (ι ⊕ κ) ℂ
local notation "p" => induced (Module.Basis.prod bU bZ) (Representation.prod τ υ)
local notation "q" => Representation.tprod (induced bU τ) (induced bZ υ)

include hU hZ in
private theorem isSemisimple_induced_prod : (p).IsSemisimpleRepresentation := by
  apply isSemisimple_induced
  rintro ⟨v, w⟩ l
  have h : (fun g ↦ l ((τ.prod υ) g (v, w))) =
      fun g ↦ (l.comp (LinearMap.inl ℂ U Z)) (τ g v) +
        (l.comp (LinearMap.inr ℂ U Z)) (υ g w) := by
    funext g
    change l (τ g v, υ g w) = l (τ g v, 0) + l (0, υ g w)
    rw [← map_add]
    simp
  rw [h]
  exact (hU _ _).add (hZ _ _)

include hU hZ in
theorem isSemisimple_tensorInduced : (q).IsSemisimpleRepresentation := by
  let : (p).IsSemisimpleRepresentation := isSemisimple_induced_prod bU bZ τ υ hU hZ
  let j := MvPolynomial.tensorEquivSum ℂ ι κ ℂ
  apply isSemisimpleRepresentation_of_surjective (ρ := p) j.symm.toLinearMap _ j.symm.surjective
  intro g a
  apply j.injective
  change j (j.symm (p g a)) = j (q g (j.symm a))
  rw [tensorEquivSum_induced, j.apply_symm_apply, j.apply_symm_apply]

include hU hZ in
/-- The diagonal invariants in the two polynomial algebras are finitely generated. -/
theorem invariantSubalgebra_tensorInduced_fg :
    (tensorInvariantSubalgebra bU bZ τ υ).FG := by
  let : (p).IsSemisimpleRepresentation := isSemisimple_induced_prod bU bZ τ υ hU hZ
  let J := MvPolynomial.homogeneousSubmodule (ι ⊕ κ) ℂ
  let : GradedAlgebra J := MvPolynomial.gradedAlgebra
  have hp := invariantSubalgebra_fg J (induced_multiplicative (bU.prod bZ) (τ.prod υ))
    (fun _ g _ h ↦ induced_isHomogeneous _ _ g h)
    (fun a ha ↦ by
      change a ∈ homogeneousSubmodule (ι ⊕ κ) ℂ 0 at ha
      rw [homogeneousSubmodule_zero] at ha
      exact Submodule.mem_one.mp ha)
  let j := MvPolynomial.tensorEquivSum ℂ ι κ ℂ
  convert hp.map j.symm.toAlgHom using 1
  ext a
  change a ∈ (q).invariants ↔ ∃ z ∈ (p).invariants, j.symm z = a
  constructor
  · intro ha
    refine ⟨j a, (Representation.mem_invariants p _).mpr fun g ↦ ?_, j.symm_apply_apply a⟩
    rw [← tensorEquivSum_induced, apply_of_mem_invariants ha]
  · rintro ⟨z, hz, rfl⟩
    refine (Representation.mem_invariants q _).mpr fun g ↦ j.injective ?_
    rw [tensorEquivSum_induced, j.apply_symm_apply, apply_of_mem_invariants hz]

end Complex

end Langlands.Algebra.PolynomialRepresentation
