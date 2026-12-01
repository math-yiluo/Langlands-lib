import Langlands.Algebra.NilpotentPresentationLift
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Bijectivity of maps of free modules from surjectivity after reduction -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Algebra

/-- A surjective linear map between free modules of the same finite rank over a
commutative ring is bijective. -/
theorem bijective_of_surjective_of_finrank_eq {R M N : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Free R M]
    [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (h : Module.finrank R M = Module.finrank R N) (Ψ : M →ₗ[R] N)
    (hΨ : Function.Surjective Ψ) : Function.Bijective Ψ := by
  let bM := Module.Free.chooseBasis R M
  let bN := Module.Free.chooseBasis R N
  have hc : Fintype.card (Module.Free.ChooseBasisIndex R N) =
      Fintype.card (Module.Free.ChooseBasisIndex R M) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex, h]
  let e : N ≃ₗ[R] M := bN.equiv bM (Fintype.equivOfCardEq hc)
  have hs : Function.Surjective (e.toLinearMap ∘ₗ Ψ) := e.surjective.comp hΨ
  have hi := OrzechProperty.injective_of_surjective_endomorphism (e.toLinearMap ∘ₗ Ψ) hs
  exact ⟨fun x y hxy => hi (by simp [hxy]), hΨ⟩

variable {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) [I.IsMaximal]
  {M N E : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
  [AddCommGroup E] [Module (R ⧸ I) E] [Module R E] [IsScalarTower R (R ⧸ I) E]

attribute [local instance] Ideal.Quotient.field

omit [Module.Free R M] [Module.Finite R M] [Module.Free R N] in
/-- Over a local ring, a linear map is surjective when it becomes surjective after
extension of scalars to the quotient by a maximal ideal. -/
theorem surjective_of_baseChange_surjective (Ψ : M →ₗ[R] N)
    (hΨK : Function.Surjective (Ψ.baseChange (R ⧸ I))) : Function.Surjective Ψ := by
  let K := R ⧸ I
  have hIle : I ≤ (⊥ : Ideal R).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top,
      ← IsLocalRing.eq_maximalIdeal (inferInstance : I.IsMaximal)]
  apply LinearMap.surjective_of_surjective_comp_mkQ Ψ I hIle
  intro q
  obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨x, hx⟩ := hΨK ((1 : K) ⊗ₜ[R] n)
  obtain ⟨m, rfl⟩ := quotientTensor_unit_surjective R M I x
  have hx' : Ψ.baseChange K ((1 : K) ⊗ₜ[R] m) = (1 : K) ⊗ₜ[R] n := hx
  refine ⟨m, ?_⟩
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq]
  have h0 : (TensorProduct.mk R K N 1) (Ψ m - n) = 0 := by
    have h1 : Ψ.baseChange K ((1 : K) ⊗ₜ[R] m) = (1 : K) ⊗ₜ[R] Ψ m :=
      LinearMap.baseChange_tmul _ _ _
    simp only [TensorProduct.mk_apply, TensorProduct.tmul_sub]
    rw [← h1, hx', sub_self]
  have := LinearMap.mem_ker.mpr h0
  rwa [LinearMap.ker_tensorProductMk] at this

/-- Let `Ψ` be a linear map between free modules of the same finite rank over a
local ring, and let `red` be a linear map from the target to a vector space over
the residue field of the same dimension. If every vector is the reduction of a
value of `Ψ`, then `Ψ` is bijective. -/
theorem bijective_of_reduction_surjective [FiniteDimensional (R ⧸ I) E]
    (hMN : Module.finrank R M = Module.finrank R N)
    (hE : Module.finrank (R ⧸ I) E = Module.finrank R N)
    (Ψ : M →ₗ[R] N) (red : N →ₗ[R] E) (hsurj : ∀ y : E, ∃ m, red (Ψ m) = y) :
    Function.Bijective Ψ := by
  let K := R ⧸ I
  let ΨK := Ψ.baseChange K
  let redK := red.liftBaseChange K
  have hcomp : Function.Surjective (redK ∘ₗ ΨK) := by
    intro y
    obtain ⟨m, hm⟩ := hsurj y
    refine ⟨1 ⊗ₜ[R] m, ?_⟩
    simp only [LinearMap.comp_apply, ΨK, redK, LinearMap.baseChange_tmul,
      LinearMap.liftBaseChange_tmul, one_smul, hm]
  have hdimM : Module.finrank K (K ⊗[R] M) = Module.finrank R M := Module.finrank_baseChange
  have hdimN : Module.finrank K (K ⊗[R] N) = Module.finrank R N := Module.finrank_baseChange
  have hinj : Function.Injective (redK ∘ₗ ΨK) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdimM, hE, hMN])).mpr hcomp
  have hΨK : Function.Surjective ΨK :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdimM, hdimN, hMN])).mp
      (Function.Injective.of_comp hinj)
  exact bijective_of_surjective_of_finrank_eq hMN Ψ (surjective_of_baseChange_surjective I Ψ hΨK)

/-- A linear map between free modules of the same finite rank over a local ring is
bijective when it reflects membership in the multiples of a maximal ideal. -/
theorem bijective_of_reduction_injective (hMN : Module.finrank R M = Module.finrank R N)
    (Ψ : M →ₗ[R] N)
    (h : ∀ x, Ψ x ∈ I • (⊤ : Submodule R N) → x ∈ I • (⊤ : Submodule R M)) :
    Function.Bijective Ψ := by
  let K := R ⧸ I
  let ΨK := Ψ.baseChange K
  have hdimM : Module.finrank K (K ⊗[R] M) = Module.finrank R M := Module.finrank_baseChange
  have hdimN : Module.finrank K (K ⊗[R] N) = Module.finrank R N := Module.finrank_baseChange
  have hinj : Function.Injective ΨK := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨m, rfl⟩ := quotientTensor_unit_surjective R M I x
    have h1 : ΨK ((1 : K) ⊗ₜ[R] m) = (1 : K) ⊗ₜ[R] Ψ m := LinearMap.baseChange_tmul _ _ _
    have h2 : Ψ m ∈ I • (⊤ : Submodule R N) := by
      rw [← LinearMap.ker_tensorProductMk (Q := N), LinearMap.mem_ker, TensorProduct.mk_apply,
        ← h1]
      exact hx
    have h3 := h m h2
    rw [← LinearMap.ker_tensorProductMk (Q := M), LinearMap.mem_ker] at h3
    exact h3
  have hΨK : Function.Surjective ΨK :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdimM, hdimN, hMN])).mp hinj
  exact bijective_of_surjective_of_finrank_eq hMN Ψ (surjective_of_baseChange_surjective I Ψ hΨK)

/-- The criterion `bijective_of_reduction_surjective` for an additive reduction
map that is semilinear along the quotient map to the residue field. -/
theorem bijective_of_reduction_surjective_of_addHom {F : Type*} [AddCommGroup F]
    [Module (R ⧸ I) F] [FiniteDimensional (R ⧸ I) F]
    (hMN : Module.finrank R M = Module.finrank R N)
    (hF : Module.finrank (R ⧸ I) F = Module.finrank R N)
    (Ψ : M →ₗ[R] N) (red : N →+ F)
    (hred : ∀ (r : R) (n : N), red (r • n) = algebraMap R (R ⧸ I) r • red n)
    (hsurj : ∀ y : F, ∃ m, red (Ψ m) = y) : Function.Bijective Ψ := by
  let : Module R F := Module.compHom F (algebraMap R (R ⧸ I))
  have : IsScalarTower R (R ⧸ I) F := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact bijective_of_reduction_surjective I hMN hF Ψ
    { toFun := red, map_add' := red.map_add, map_smul' := hred } hsurj

end Langlands.Algebra
