import Langlands.Geometry.EtaleSmoothProperPurity
import Langlands.Geometry.EtaleConstantFrobeniusComparison
import Langlands.Geometry.EtaleAdicFrobeniusPolynomial
import Langlands.Geometry.LambdaAdicEigenvalues

/-! # Integer polynomials in the Frobenius operator on constant coefficients, level by level

For the geometric fibre `X̄` of a scheme `X₀` over a finite field and a system `L` of sheaves of
`𝒪`-modules on `X₀` whose level `n` is isomorphic to the constant sheaf `𝒪 / 𝔪^{n+1}`, an integer
polynomial `R` with `R(γ^*) = 0` on weil-conjectures' pro-étale cohomology `Hⁱ(X̄, ℚ̄_ℓ)` gives
`ℓ^c · Q(T_n) = 0` for the Frobenius operator `T_n` of `Φʲ` on every `Hⁱ(X̄, pr^* L_n)`, with
`R = Q ∘ Xʲ` and `c` independent of `n` (`exists_pow_smul_aeval_frobeniusOperator_app_eq_zero`).
Such a bound passes to `K ⊗ lim_n` (`aeval_baseChange_limMap_eq_zero`), and eigenvalues of the
complexified operator are then roots of `Q` (`aeval_eq_zero_of_hasEigenvalue_baseChange`).
-/

noncomputable section

universe u wY wR

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Geometry.LambdaAdicConstantFrobeniusLevel

set_option autoImplicit false

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.ProEtale Polynomial
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz Langlands.Geometry.EtaleSmoothProperPurity
open Langlands.Geometry.EtaleConstantFrobeniusComparison
open Langlands.Geometry.EtaleAdicFrobeniusPolynomial Langlands.Geometry.LambdaAdicTorsionBound
open Langlands.Geometry.LambdaAdicEigenvalues
open scoped TensorProduct

section Limit

variable {R : Type u} [CommRing R] {D : ℕᵒᵖ ⥤ ModuleCat.{u} R} (T : D ⟶ D)

/-- A bound `N · Q(T_n) = 0` on every level gives `N · Q(lim T) = 0` on the inverse limit. -/
theorem nsmul_aeval_limMap_eq_zero {N : ℕ} (Q : ℤ[X])
    (h : ∀ (n : ℕ) (y : D.obj (op n)), N • aeval (T.app (op n)).hom Q y = 0) (y : ↑(limit D)) :
    N • aeval (limMap T).hom Q y = 0 := by
  refine Concrete.limit_ext D _ _ fun n => ?_
  have hT : ∀ y : ↑(limit D), (limit.π D n).hom ((limMap T).hom y) =
      (T.app n).hom ((limit.π D n).hom y) := fun y => by
    rw [← ModuleCat.comp_apply, limMap_π, ModuleCat.comp_apply]
  change (limit.π D n).hom (N • aeval (limMap T).hom Q y) = (limit.π D n).hom 0
  rw [map_nsmul, map_zero, map_aeval_apply (limit.π D n).hom hT Q y]
  exact h n.unop _

/-- A bound `N · Q(T_n) = 0` on every level with `N` invertible in `K` gives `Q(T_K) = 0` on
`K ⊗ lim_n D_n`. -/
theorem aeval_baseChange_limMap_eq_zero {K : Type u} [Field K] [Algebra R K] {N : ℕ}
    (hN : (N : K) ≠ 0) (Q : ℤ[X])
    (h : ∀ (n : ℕ) (y : D.obj (op n)), N • aeval (T.app (op n)).hom Q y = 0) :
    aeval ((limMap T).hom.baseChange K) Q = 0 := by
  have h1 : N • aeval (limMap T).hom Q = 0 :=
    LinearMap.ext (nsmul_aeval_limMap_eq_zero T Q h)
  have h2 : aeval ((limMap T).hom.baseChange K) Q = (aeval (limMap T).hom Q).baseChange K := by
    have := aeval_baseChange (A := K) (limMap T).hom (Q.map (algebraMap ℤ R))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap R K).comp (algebraMap ℤ R))
      (algebraMap ℤ K), aeval_map_algebraMap, aeval_map_algebraMap] at this
  have h3 : ((N : R) • aeval (limMap T).hom Q).baseChange K = 0 := by
    rw [Nat.cast_smul_eq_nsmul, h1, LinearMap.baseChange_zero]
  rw [h2]
  refine LinearMap.ext fun z => ?_
  have h4 := congrArg (fun g : Module.End K (K ⊗[R] ↑(limit D)) => g z) h3
  simp only [LinearMap.baseChange_smul, LinearMap.smul_apply, LinearMap.zero_apply] at h4
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul K] at h4
  rw [LinearMap.zero_apply, ← one_smul K ((LinearMap.baseChange K _) z), ← inv_mul_cancel₀ hN,
    mul_smul, h4, smul_zero]

end Limit

/-- An eigenvalue of the complexification of an endomorphism killed by an integer polynomial `Q`
is a root of `Q`. -/
theorem aeval_eq_zero_of_hasEigenvalue_baseChange {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : Module.End K V} {Q : ℤ[X]} (hQ : aeval f Q = 0) (ι : K →+* ℂ) {z : ℂ}
    (hz : letI : Algebra K ℂ := ι.toAlgebra; Module.End.HasEigenvalue (f.baseChange ℂ) z) :
    aeval z Q = 0 := by
  let _ : Algebra K ℂ := ι.toAlgebra
  have h := isRoot_of_hasEigenvalue_baseChange_of_aeval_eq_zero
    (P := Q.map (algebraMap ℤ K)) (by rwa [aeval_map_algebraMap]) hz
  rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap K ℂ).comp (algebraMap ℤ K))
    (algebraMap ℤ ℂ), IsRoot.def, eval_map_algebraMap] at h

/-- `ℓ^{n+1}` kills `𝒪 / 𝔪^{n+1}` when `ℓ ∈ 𝔪`. -/
theorem pow_nsmul_quotient_eq_zero {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] {l : ℕ}
    (hl : (l : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪) (n : ℕ)
    (x : 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ (n + 1)) : l ^ (n + 1) • x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_nsmul, nsmul_eq_mul, Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hl _)

section Level

open FiniteField Scheme.Hom

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k))
  {𝒪 : Type u} [CommRing 𝒪] [HasDerivedCategory.{wY} (ModuleSheaf f₀.geometricFiber 𝒪)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)] (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪)

/-- The Frobenius coefficient of `Φʲ` on the pullback of `L` to the geometric fibre. -/
abbrev fibreFrobeniusCoefficient (j : ℕ) :
    (L ⋙ inverseImage f₀.geometricFiberProj 𝒪) ⋙ inverseImage (fibreFrobeniusPow f₀ j) 𝒪 ⟶
      L ⋙ inverseImage f₀.geometricFiberProj 𝒪 :=
  (Functor.associator L (inverseImage f₀.geometricFiberProj 𝒪)
      (inverseImage (fibreFrobeniusPow f₀ j) 𝒪)).hom ≫
    Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ f₀.geometricFiberProj
      (fibreFrobeniusPow f₀ j) j (fibreFrobeniusPow_comp_geometricFiberProj f₀ j))

/-- At level `n`, the Frobenius operator is the cohomology pullback along `Φʲ` with the
Frobenius coefficient. -/
theorem frobeniusOperator_app (i j n : ℕ) :
    (frobeniusOperator (S := L ⋙ inverseImage f₀.geometricFiberProj 𝒪) i
      (fibreFrobeniusCoefficient f₀ L j)).app (op n) =
      cohomologyPullbackWithCoefficients (fibreFrobeniusPow f₀ j) 𝒪 i
        ((frobeniusCoefficient (𝒪 := 𝒪) f₀ f₀.geometricFiberProj (fibreFrobeniusPow f₀ j) j
          (fibreFrobeniusPow_comp_geometricFiberProj f₀ j)).app (L.obj (op n))) := by
  simp only [frobeniusOperator, cohomologyPullbackWithCoefficients, fibreFrobeniusCoefficient,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp]
  rfl

variable [IsLocalRing 𝒪] [IsNoetherianRing 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]

/-- **Uniform annihilation on the levels.** Let `X̄` be quasi-compact and quasi-separated with
finite groups `Hᵠ(X̄, ℤ/ℓᵐ)`, `ℓ ∈ 𝔪`, and let level `n` of `L` be isomorphic to the constant
sheaf `𝒪 / 𝔪^{n+1}`. If `Q ∈ ℤ[X]` satisfies `(Q ∘ Xʲ)(γ^*) = 0` on `Hⁱ(X̄, ℚ̄_ℓ)`, there is `c`
with `ℓ^c · Q(T_n) = 0` for the Frobenius operator `T_n` of `Φʲ` on `Hⁱ(X̄, pr^* L_n)`, for all
`n`. -/
theorem exists_pow_smul_aeval_frobeniusOperator_app_eq_zero
    [CompactSpace f₀.geometricFiber] [QuasiSeparatedSpace f₀.geometricFiber]
    {l : ℕ} [Fact l.Prime] (hl : (l : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪)
    (hfin : ∀ m q, Finite (FiniteAdicH f₀.geometricFiber l m q))
    (hL : ∀ n : ℕ, Nonempty (L.obj (op n) ≅
      (constantSheaf X₀.smallEtaleTopology (ModuleCat.{u} 𝒪)).obj
        (ModuleCat.of 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ (n + 1)))))
    (i j : ℕ) (hj : 0 < j) (Q : ℤ[X])
    (hQ : aeval (adicConstantHPullback l f₀.geometricGaloisFrobenius.asIso i)
      (Q.comp (X ^ j)) = 0) :
    ∃ c : ℕ, ∀ (n : ℕ)
      (y : ((L ⋙ inverseImage f₀.geometricFiberProj 𝒪) ⋙
        cohomology f₀.geometricFiber 𝒪 i).obj (op n)),
      (l ^ c) • aeval ((frobeniusOperator (S := L ⋙ inverseImage f₀.geometricFiberProj 𝒪) i
        (fibreFrobeniusCoefficient f₀ L j)).app (op n)).hom Q y = 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_nsmul_aeval_continuousSheafHPullback_pi_eq_zero
    f₀.geometricGaloisFrobenius.asIso hfin i (Q.comp (X ^ j)) hQ
  refine ⟨c, fun n y => ?_⟩
  obtain ⟨α⟩ := hL n
  let M := ModuleCat.of 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ (n + 1))
  obtain ⟨ι, _, m, ⟨ε⟩⟩ :=
    exists_addEquiv_pi_quotient l M (n + 1) (pow_nsmul_quotient_eq_zero hl n)
  let A := ∀ k, ℤ_[l] ⧸ (PadicInt.powOpenAddSubgroup l (m k) : AddSubgroup ℤ_[l])
  let β := (inverseImage f₀.geometricFiberProj 𝒪).map α.hom ≫
    (inverseImageConstantIso f₀.geometricFiberProj 𝒪).hom.app M
  let Ψ : (cohomology f₀.geometricFiber 𝒪 i).obj
      ((inverseImage f₀.geometricFiberProj 𝒪).obj (L.obj (op n))) →+
        Sheaf.H (continuousSheaf f₀.geometricFiber A) i :=
    (constantToContinuousH f₀.geometricFiber M ε i).comp
      ((cohomology f₀.geometricFiber 𝒪 i).map β).hom.toAddMonoidHom
  have hΨ : Function.Injective Ψ :=
    (injective_constantToContinuousH M ε i).comp
      (ConcreteCategory.bijective_of_isIso ((cohomology f₀.geometricFiber 𝒪 i).map β)).1
  let P := (continuousSheafHPullback f₀.geometricGaloisFrobenius.asIso A i).toIntLinearMap
  have hT : ∀ y, Ψ (((frobeniusOperator (S := L ⋙ inverseImage f₀.geometricFiberProj 𝒪) i
      (fibreFrobeniusCoefficient f₀ L j)).app (op n)).hom y) = (P ^ j) (Ψ y) := by
    intro y
    rw [frobeniusOperator_app, Module.End.pow_apply]
    exact constantToContinuousH_frobenius f₀ M ε j i hj (L.obj (op n)) α.hom y
  apply hΨ
  rw [map_nsmul, map_aeval_apply Ψ hT Q y, map_zero,
    show aeval (P ^ j) Q = aeval P (Q.comp (X ^ j)) by rw [aeval_comp, aeval_X_pow]]
  exact hc ι m (Ψ y)

end Level

end Langlands.Geometry.LambdaAdicConstantFrobeniusLevel
