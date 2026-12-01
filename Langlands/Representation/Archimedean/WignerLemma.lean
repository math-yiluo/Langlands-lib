import Langlands.Representation.Archimedean.RelativeLieCohomology
import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# Wigner's lemma for relative Lie algebra cohomology

Let `a, b : ι → 𝔤` be a finite family whose tensor `∑ᵢ aᵢ ⊗ bᵢ ∈ 𝔤 ⊗ 𝔤` is symmetric and
`𝔤`-invariant (for a Lie algebra with a nondegenerate invariant symmetric bilinear form and
dual bases `(aᵢ)`, `(bᵢ)`, the Casimir tensor). For a representation `π` the operator
`Ω_π = ∑ᵢ π(aᵢ) π(bᵢ)` commutes with `π`. For two representations `π` on `V` and `σ` on `W`,
this file constructs the explicit homotopy
`(H f)(x₁, …, x_q) = ∑ᵢ T(bᵢ) f(aᵢ, x₁, …, x_q)`, `T(Y) = π(Y) ⊗ 1 - 1 ⊗ σ(Y)`, on the
cochains of `𝔤` with values in `V ⊗ W` and proves `d H + H d = Ω_π ⊗ 1 - 1 ⊗ Ω_σ`. The
homotopy preserves relative cochains, so when `Ω_π ⊗ 1 - 1 ⊗ Ω_σ` is bijective every
relative cohomology group `H^q(𝔤, 𝔨; V ⊗ W)` vanishes. This is Wigner's lemma in the form of
Vogan and Zuckerman, *Unitary representations with non-zero cohomology*, Compositio Math. 53
(1984), Proposition 5.4(b) (printed p. 74). See `WignerLemma.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uR uL uV uW uM uι

variable {R : Type uR} [CommRing R] {L : Type uL} [LieRing L] [LieAlgebra R L]
  {ι : Type uι} [Fintype ι]

section Tensor

variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- A bilinear map sends two equal sums of pure tensors to equal sums. -/
theorem sum_bilinear_eq_of_sum_tmul_eq (B : L →ₗ[R] L →ₗ[R] M) {x y x' y' : ι → L}
    (h : ∑ i, x i ⊗ₜ[R] y i = ∑ i, x' i ⊗ₜ[R] y' i) :
    ∑ i, B (x i) (y i) = ∑ i, B (x' i) (y' i) := by
  have := congrArg (TensorProduct.lift B) h
  simpa only [map_sum, TensorProduct.lift.tmul] using this

/-- A bilinear map applied to a `𝔤`-invariant tensor. -/
theorem sum_bilinear_lie_eq_zero (B : L →ₗ[R] L →ₗ[R] M) {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[R] b i + a i ⊗ₜ[R] ⁅x, b i⁆) = 0) (x : L) :
    ∑ i, (B ⁅x, a i⁆ (b i) + B (a i) ⁅x, b i⁆) = 0 := by
  have := congrArg (TensorProduct.lift B) (hinv x)
  simpa only [map_sum, map_add, TensorProduct.lift.tmul, map_zero] using this

end Tensor

section Casimir

variable {V : Type uV} [AddCommGroup V] [Module R V]

/-- The Casimir-type operator `Ω_π = ∑ᵢ π(aᵢ) π(bᵢ)` of a finite family of pairs
`(aᵢ, bᵢ)` in a representation `π`. -/
def casimirOperator (a b : ι → L) (π : L →ₗ⁅R⁆ Module.End R V) : Module.End R V :=
  ∑ i, π (a i) * π (b i)

/-- The value of `Ω_π` at a vector. -/
theorem casimirOperator_apply (a b : ι → L) (π : L →ₗ⁅R⁆ Module.End R V) (v : V) :
    casimirOperator a b π v = ∑ i, π (a i) (π (b i) v) := by
  simp [casimirOperator]

/-- For a `𝔤`-invariant tensor `∑ᵢ aᵢ ⊗ bᵢ`, the operator `Ω_π` commutes with `π`. -/
theorem casimirOperator_commute {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[R] b i + a i ⊗ₜ[R] ⁅x, b i⁆) = 0)
    (π : L →ₗ⁅R⁆ Module.End R V) (x : L) :
    π x * casimirOperator a b π = casimirOperator a b π * π x := by
  have h := sum_bilinear_lie_eq_zero
    ((LinearMap.mul R (Module.End R V)).compl₁₂ (π : L →ₗ[R] Module.End R V)
      (π : L →ₗ[R] Module.End R V)) hinv x
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LieHom.coe_toLinearMap,
    LieHom.map_lie, LieRing.of_associative_ring_bracket] at h
  rw [← sub_eq_zero, casimirOperator, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

/-- For a symmetric tensor `∑ᵢ aᵢ ⊗ bᵢ`, `Ω_π = ∑ᵢ π(bᵢ) π(aᵢ)`. -/
theorem casimirOperator_symm {a b : ι → L}
    (hsym : ∑ i, a i ⊗ₜ[R] b i = ∑ i, b i ⊗ₜ[R] a i)
    (π : L →ₗ⁅R⁆ Module.End R V) :
    casimirOperator a b π = ∑ i, π (b i) * π (a i) :=
  sum_bilinear_eq_of_sum_tmul_eq
    ((LinearMap.mul R (Module.End R V)).compl₁₂ (π : L →ₗ[R] Module.End R V)
      (π : L →ₗ[R] Module.End R V)) hsym

end Casimir

section Homotopy

variable {V : Type uV} [AddCommGroup V] [Module R V] {W : Type uW} [AddCommGroup W]
  [Module R W]

/-- Membership in the relative cochains, unfolded. -/
theorem mem_relativeCochains_iff (π : L →ₗ⁅R⁆ Module.End R V) (k : LieSubalgebra R L)
    (q : ℕ) (f : L [⋀^Fin q]→ₗ[R] V) :
    f ∈ relativeCochains π k q ↔ (∀ (x : Fin q → L) (i : Fin q), x i ∈ k → f x = 0) ∧
      ∀ y ∈ k, ∀ x : Fin q → L, π y (f x) = ∑ i : Fin q, f (Function.update x i ⁅y, x i⁆) :=
  Iff.rfl

/-- A linear map commuting with the action of `𝔨` preserves relative cochains. -/
theorem compAlternatingMap_mem_relativeCochains (π : L →ₗ⁅R⁆ Module.End R V)
    (k : LieSubalgebra R L) (E : Module.End R V) (hE : ∀ y ∈ k, E * π y = π y * E) {q : ℕ}
    {f : L [⋀^Fin q]→ₗ[R] V} (hf : f ∈ relativeCochains π k q) :
    E.compAlternatingMap f ∈ relativeCochains π k q := by
  rw [mem_relativeCochains_iff] at hf ⊢
  refine ⟨fun x i hx => ?_, fun y hy x => ?_⟩
  · simp [hf.1 x i hx]
  · have h := LinearMap.congr_fun (hE y hy) (f x)
    simp only [Module.End.mul_apply] at h
    simp only [LinearMap.compAlternatingMap_apply, ← h, hf.2 y hy x, map_sum]

/-- A linear map commuting with the action of `𝔤` commutes with the Chevalley–Eilenberg
differential. -/
theorem chevalleyEilenbergDifferential_compAlternatingMap (π : L →ₗ⁅R⁆ Module.End R V)
    (E : Module.End R V) (hE : ∀ y, E * π y = π y * E) (q : ℕ) (f : L [⋀^Fin q]→ₗ[R] V)
    (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π q (E.compAlternatingMap f) x =
      E (chevalleyEilenbergDifferential π q f x) := by
  have h : ∀ y v, E (π y v) = π y (E v) := fun y v => by
    simpa only [Module.End.mul_apply] using LinearMap.congr_fun (hE y) v
  simp only [chevalleyEilenbergDifferential_apply, LinearMap.compAlternatingMap_apply, map_add,
    map_sum, map_zsmul, h]

/-- `(-1)^(j + 1) = -(-1)^j` for `j : Fin n`. -/
theorem neg_one_pow_succ_val {n : ℕ} (j : Fin n) :
    ((-1 : ℤ) ^ ((j.succ : Fin (n + 1)) : ℕ)) = -((-1 : ℤ) ^ (j : ℕ)) := by
  rw [Fin.val_succ, pow_succ, mul_neg_one]

/-- Deleting entry `j + 1` of `(u, x₀, …, x_q)` gives `u` followed by `x` with `x_j`
deleted. -/
theorem removeNth_succ_cons {α : Type*} {q : ℕ} (u : α) (x : Fin (q + 1) → α)
    (j : Fin (q + 1)) :
    Fin.removeNth j.succ (Fin.cons u x : Fin (q + 2) → α) = Fin.cons u (Fin.removeNth j x) :=
  Fin.cons_comp_succ_succAbove u x j

/-- The differential of an alternating map at `(u, x₀, …, x_q)`, expanded along the first
argument. -/
theorem chevalleyEilenbergDifferential_cons (π : L →ₗ⁅R⁆ Module.End R V) (q : ℕ)
    (f : L [⋀^Fin (q + 1)]→ₗ[R] V) (u : L) (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π (q + 1) f (Fin.cons u x) =
      π u (f x) - ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        (π (x j) (f (Fin.cons u (Fin.removeNth j x))) +
          (f (Fin.cons ⁅u, x j⁆ (Fin.removeNth j x)) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
              f (Fin.cons u (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆)))) := by
  have h0 : ∑ i ∈ Finset.univ.filter
      (fun i : Fin (q + 1) => (i : ℕ) < ((0 : Fin (q + 2)) : ℕ)),
        ((-1 : ℤ) ^ ((0 : Fin (q + 2)) : ℕ)) • f (Function.update
          (Fin.removeNth 0 (Fin.cons u x : Fin (q + 2) → L)) i
          ⁅(Fin.cons u x : Fin (q + 2) → L) i.castSucc,
            (Fin.cons u x : Fin (q + 2) → L) 0⁆) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp at hi
  have hsucc : ∀ j : Fin (q + 1),
      ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => (i : ℕ) < (j.succ : ℕ)),
        ((-1 : ℤ) ^ (j.succ : ℕ)) • f (Function.update
          (Fin.removeNth j.succ (Fin.cons u x : Fin (q + 2) → L)) i
          ⁅(Fin.cons u x : Fin (q + 2) → L) i.castSucc,
            (Fin.cons u x : Fin (q + 2) → L) j.succ⁆) =
      -(((-1 : ℤ) ^ (j : ℕ)) • (f (Fin.cons ⁅u, x j⁆ (Fin.removeNth j x)) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
              f (Fin.cons u (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆)))) := by
    intro j
    rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter, neg_one_pow_succ_val]
    have hz : ((0 : Fin (q + 1)) : ℕ) < (j.succ : ℕ) := by simp
    rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, removeNth_succ_cons,
      Fin.update_cons_zero, Fin.val_succ, add_lt_add_iff_right]
    rw [smul_add, neg_add, Finset.smul_sum, ← Finset.sum_neg_distrib, neg_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [← Fin.succ_castSucc, Fin.cons_succ, ← Fin.cons_update, neg_smul]
    · simp
  rw [chevalleyEilenbergDifferential_apply, Fin.sum_univ_succ (n := q + 1),
    Fin.sum_univ_succ (n := q + 1), h0, zero_add]
  simp only [hsucc]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero,
    Fin.removeNth_zero, Fin.tail_cons, Fin.cons_succ, removeNth_succ_cons, neg_one_pow_succ_val,
    neg_smul, Finset.sum_neg_distrib, smul_add, Finset.sum_add_distrib]
  abel

/-- The operator `T(Y) = π(Y) ⊗ 1 - 1 ⊗ σ(Y)` on `V ⊗ W`. -/
def wignerOperator (π : L →ₗ⁅R⁆ Module.End R V) (σ : L →ₗ⁅R⁆ Module.End R W) :
    L →ₗ[R] Module.End R (V ⊗[R] W) where
  toFun Y := (π Y).rTensor W - (σ Y).lTensor V
  map_add' Y Z := by
    simp only [map_add, LinearMap.rTensor_add, LinearMap.lTensor_add]
    abel
  map_smul' c Y := by
    simp only [map_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul, smul_sub,
      RingHom.id_apply]

/-- The value of `T(Y)` on a pure tensor. -/
theorem wignerOperator_tmul (π : L →ₗ⁅R⁆ Module.End R V) (σ : L →ₗ⁅R⁆ Module.End R W) (Y : L)
    (v : V) (w : W) : wignerOperator π σ Y (v ⊗ₜ w) = π Y v ⊗ₜ w - v ⊗ₜ σ Y w :=
  rfl

/-- `[π(x) ⊗ 1 + 1 ⊗ σ(x), T(Y)] = T([x, Y])`. -/
theorem lieTensorRepresentation_wignerOperator (π : L →ₗ⁅R⁆ Module.End R V)
    (σ : L →ₗ⁅R⁆ Module.End R W) (x Y : L) (t : V ⊗[R] W) :
    lieTensorRepresentation π σ x (wignerOperator π σ Y t) =
      wignerOperator π σ Y (lieTensorRepresentation π σ x t) + wignerOperator π σ ⁅x, Y⁆ t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]; abel
  | tmul v w =>
    simp only [wignerOperator_tmul, lieTensorRepresentation_tmul, map_sub, map_add,
      LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

/-- The difference `Ω_π ⊗ 1 - 1 ⊗ Ω_σ` of the Casimir-type operators on `V ⊗ W`. -/
def casimirDifference (a b : ι → L) (π : L →ₗ⁅R⁆ Module.End R V)
    (σ : L →ₗ⁅R⁆ Module.End R W) : Module.End R (V ⊗[R] W) :=
  (casimirOperator a b π).rTensor W - (casimirOperator a b σ).lTensor V

/-- `∑ᵢ T(bᵢ) (π(aᵢ) ⊗ 1 + 1 ⊗ σ(aᵢ)) = Ω_π ⊗ 1 - 1 ⊗ Ω_σ` for a symmetric tensor. -/
theorem sum_wignerOperator_lieTensorRepresentation {a b : ι → L}
    (hsym : ∑ i, a i ⊗ₜ[R] b i = ∑ i, b i ⊗ₜ[R] a i) (π : L →ₗ⁅R⁆ Module.End R V)
    (σ : L →ₗ⁅R⁆ Module.End R W) (t : V ⊗[R] W) :
    ∑ i, wignerOperator π σ (b i) (lieTensorRepresentation π σ (a i) t) =
      casimirDifference a b π σ t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, Finset.sum_add_distrib, hs, ht]
  | tmul v w =>
    have hcross : ∑ i, π (a i) v ⊗ₜ[R] σ (b i) w = ∑ i, π (b i) v ⊗ₜ[R] σ (a i) w :=
      sum_bilinear_eq_of_sum_tmul_eq
      (LinearMap.mk₂ R (fun u u' : L => π u v ⊗ₜ[R] σ u' w)
        (by intros; simp [TensorProduct.add_tmul])
        (by intros; simp [TensorProduct.smul_tmul'])
        (by intros; simp [TensorProduct.tmul_add])
        (by intros; simp [TensorProduct.tmul_smul])) hsym
    have hπ := LinearMap.congr_fun (casimirOperator_symm hsym π) v
    have hσ := LinearMap.congr_fun (casimirOperator_symm hsym σ) w
    simp only [LinearMap.sum_apply, Module.End.mul_apply] at hπ hσ
    simp only [casimirDifference, LinearMap.sub_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, hπ, hσ, lieTensorRepresentation_tmul, map_add,
      wignerOperator_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross]
    abel

/-- For a `𝔤`-invariant tensor, `Ω_π ⊗ 1 - 1 ⊗ Ω_σ` commutes with the action of `𝔤` on
`V ⊗ W`. -/
theorem casimirDifference_commute {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[R] b i + a i ⊗ₜ[R] ⁅x, b i⁆) = 0)
    (π : L →ₗ⁅R⁆ Module.End R V) (σ : L →ₗ⁅R⁆ Module.End R W) (x : L) :
    casimirDifference a b π σ * lieTensorRepresentation π σ x =
      lieTensorRepresentation π σ x * casimirDifference a b π σ := by
  have hπ := casimirOperator_commute hinv π x
  have hσ := casimirOperator_commute hinv σ x
  apply TensorProduct.ext'
  intro v w
  have hπv := LinearMap.congr_fun hπ v
  have hσw := LinearMap.congr_fun hσ w
  simp only [Module.End.mul_apply] at hπv hσw
  simp only [casimirDifference, Module.End.mul_apply, LinearMap.sub_apply,
    lieTensorRepresentation_tmul, map_add, map_sub, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, hπv, hσw]
  abel

/-- If `Ω_σ` is the scalar `c`, then `Ω_π ⊗ 1 - 1 ⊗ Ω_σ = (Ω_π - c) ⊗ 1`. -/
theorem casimirDifference_eq_rTensor (a b : ι → L) (π : L →ₗ⁅R⁆ Module.End R V)
    (σ : L →ₗ⁅R⁆ Module.End R W) {c : R}
    (hσ : casimirOperator a b σ = c • (1 : Module.End R W)) :
    casimirDifference a b π σ =
      (casimirOperator a b π - c • (1 : Module.End R V)).rTensor W := by
  apply TensorProduct.ext'
  intro v w
  simp only [casimirDifference, hσ, LinearMap.sub_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, LinearMap.smul_apply, Module.End.one_apply,
    TensorProduct.sub_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- If `Ω_σ` is the scalar `c` and `Ω_π - c` is bijective, then `Ω_π ⊗ 1 - 1 ⊗ Ω_σ` is
bijective. -/
theorem bijective_casimirDifference (a b : ι → L) (π : L →ₗ⁅R⁆ Module.End R V)
    (σ : L →ₗ⁅R⁆ Module.End R W) {c : R}
    (hσ : casimirOperator a b σ = c • (1 : Module.End R W))
    (h : Function.Bijective (casimirOperator a b π - c • (1 : Module.End R V))) :
    Function.Bijective (casimirDifference a b π σ) := by
  have hcoe : ((LinearEquiv.ofBijective _ h : V ≃ₗ[R] V) : V →ₗ[R] V) =
      casimirOperator a b π - c • (1 : Module.End R V) :=
    LinearMap.ext fun _ => rfl
  have he := (LinearEquiv.rTensor W (LinearEquiv.ofBijective _ h)).bijective
  rwa [← LinearEquiv.coe_coe, LinearEquiv.coe_rTensor, hcoe,
    ← casimirDifference_eq_rTensor a b π σ hσ] at he

/-- For a `𝔤`-invariant tensor `∑ᵢ aᵢ ⊗ bᵢ` and a linear map `g : 𝔤 → V ⊗ W`, moving the
action of `y` past the operators `T(bᵢ)`:
`∑ᵢ y · T(bᵢ) g(aᵢ) = ∑ᵢ T(bᵢ) (y · g(aᵢ)) + ∑ᵢ T(bᵢ) g([aᵢ, y])`. -/
theorem sum_lieTensorRepresentation_wignerOperator {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[R] b i + a i ⊗ₜ[R] ⁅x, b i⁆) = 0)
    (π : L →ₗ⁅R⁆ Module.End R V) (σ : L →ₗ⁅R⁆ Module.End R W) (y : L)
    (g : L →ₗ[R] V ⊗[R] W) :
    ∑ i, lieTensorRepresentation π σ y (wignerOperator π σ (b i) (g (a i))) =
      ∑ i, wignerOperator π σ (b i) (lieTensorRepresentation π σ y (g (a i))) +
        ∑ i, wignerOperator π σ (b i) (g ⁅a i, y⁆) := by
  have h := sum_bilinear_lie_eq_zero
    (LinearMap.mk₂ R (fun u u' : L => wignerOperator π σ u' (g u))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)) hinv y
  simp only [LinearMap.mk₂_apply] at h
  simp only [lieTensorRepresentation_wignerOperator, Finset.sum_add_distrib]
  rw [add_right_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lie_skew (a i) y, map_neg, map_neg]
  abel

/-- The linear map `u ↦ f(u, x₁, …, x_q)` obtained by fixing all but the first argument of
an alternating map. -/
def consLinearMap {M : Type uM} [AddCommGroup M] [Module R M] {q : ℕ}
    (f : L [⋀^Fin (q + 1)]→ₗ[R] M) (x : Fin q → L) : L →ₗ[R] M where
  toFun u := f.curryLeft u x
  map_add' u v := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

/-- The value of `consLinearMap f x` at `u`. -/
theorem consLinearMap_apply {M : Type uM} [AddCommGroup M] [Module R M] {q : ℕ}
    (f : L [⋀^Fin (q + 1)]→ₗ[R] M) (x : Fin q → L) (u : L) :
    consLinearMap f x u = f (Fin.cons u x) :=
  rfl

/-- The Wigner homotopy `(H f)(x₁, …, x_q) = ∑ᵢ T(bᵢ) f(aᵢ, x₁, …, x_q)`. -/
def wignerHomotopy (a b : ι → L) (π : L →ₗ⁅R⁆ Module.End R V) (σ : L →ₗ⁅R⁆ Module.End R W)
    (q : ℕ) (f : L [⋀^Fin (q + 1)]→ₗ[R] V ⊗[R] W) : L [⋀^Fin q]→ₗ[R] V ⊗[R] W :=
  ∑ i, (wignerOperator π σ (b i)).compAlternatingMap (f.curryLeft (a i))

/-- The value of the Wigner homotopy at `x`. -/
theorem wignerHomotopy_apply (a b : ι → L) (π : L →ₗ⁅R⁆ Module.End R V)
    (σ : L →ₗ⁅R⁆ Module.End R W) (q : ℕ) (f : L [⋀^Fin (q + 1)]→ₗ[R] V ⊗[R] W)
    (x : Fin q → L) :
    wignerHomotopy a b π σ q f x = ∑ i, wignerOperator π σ (b i) (f (Fin.cons (a i) x)) := by
  simp only [wignerHomotopy, FunLike.coe_sum, Finset.sum_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.curryLeft_apply_apply]
  rfl

/-- The homotopy identity `d (H f) + H (d f) = (Ω_π ⊗ 1 - 1 ⊗ Ω_σ) f` in positive degree,
evaluated at `x`. -/
theorem wignerHomotopy_identity {a b : ι → L}
    (hsym : ∑ i, a i ⊗ₜ[R] b i = ∑ i, b i ⊗ₜ[R] a i)
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[R] b i + a i ⊗ₜ[R] ⁅x, b i⁆) = 0)
    (π : L →ₗ⁅R⁆ Module.End R V) (σ : L →ₗ⁅R⁆ Module.End R W) (q : ℕ)
    (f : L [⋀^Fin (q + 1)]→ₗ[R] V ⊗[R] W) (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential (lieTensorRepresentation π σ) q
        (wignerHomotopy a b π σ q f) x +
      ∑ i, wignerOperator π σ (b i)
        (chevalleyEilenbergDifferential (lieTensorRepresentation π σ) (q + 1) f
          (Fin.cons (a i) x)) =
      casimirDifference a b π σ (f x) := by
  -- the terms of `d (H f)` and of `H (d f)` in which `x j` acts or is bracketed
  have key' : ∀ j : Fin (q + 1),
      ∑ l, lieTensorRepresentation π σ (x j)
          (wignerOperator π σ (b l) (f (Fin.cons (a l) (Fin.removeNth j x)))) =
        ∑ l, wignerOperator π σ (b l)
            (lieTensorRepresentation π σ (x j) (f (Fin.cons (a l) (Fin.removeNth j x)))) +
          ∑ l, wignerOperator π σ (b l) (f (Fin.cons ⁅a l, x j⁆ (Fin.removeNth j x))) := by
    intro j
    simpa only [consLinearMap_apply] using
      sum_lieTensorRepresentation_wignerOperator hinv π σ (x j)
        (consLinearMap f (Fin.removeNth j x))
  -- `H (d f)`
  have hH : ∑ l, wignerOperator π σ (b l)
        (chevalleyEilenbergDifferential (lieTensorRepresentation π σ) (q + 1) f
          (Fin.cons (a l) x)) =
      casimirDifference a b π σ (f x) - ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        (∑ l, wignerOperator π σ (b l)
            (lieTensorRepresentation π σ (x j) (f (Fin.cons (a l) (Fin.removeNth j x)))) +
          (∑ l, wignerOperator π σ (b l) (f (Fin.cons ⁅a l, x j⁆ (Fin.removeNth j x))) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
              ∑ l, wignerOperator π σ (b l) (f (Fin.cons (a l)
                (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆))))) := by
    simp only [chevalleyEilenbergDifferential_cons, map_sub, map_sum, map_zsmul, map_add,
      Finset.sum_sub_distrib, sum_wignerOperator_lieTensorRepresentation hsym]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (s := Finset.univ)]
  -- `d (H f)`
  have hd : chevalleyEilenbergDifferential (lieTensorRepresentation π σ) q
        (wignerHomotopy a b π σ q f) x =
      ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ l, lieTensorRepresentation π σ (x j)
          (wignerOperator π σ (b l) (f (Fin.cons (a l) (Fin.removeNth j x)))) +
      ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
          ∑ l, wignerOperator π σ (b l) (f (Fin.cons (a l)
            (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆))) := by
    rw [chevalleyEilenbergDifferential_apply]
    simp only [wignerHomotopy_apply, map_sum, Finset.smul_sum]
  rw [hd, hH]
  simp only [key', smul_add, Finset.sum_add_distrib]
  abel

/-- The homotopy identity in degree `0`: `H (d f) = (Ω_π ⊗ 1 - 1 ⊗ Ω_σ) f`. -/
theorem wignerHomotopy_identity_zero {a b : ι → L}
    (hsym : ∑ i, a i ⊗ₜ[R] b i = ∑ i, b i ⊗ₜ[R] a i)
    (π : L →ₗ⁅R⁆ Module.End R V) (σ : L →ₗ⁅R⁆ Module.End R W)
    (f : L [⋀^Fin 0]→ₗ[R] V ⊗[R] W) (x : Fin 0 → L) :
    ∑ i, wignerOperator π σ (b i)
        (chevalleyEilenbergDifferential (lieTensorRepresentation π σ) 0 f (Fin.cons (a i) x)) =
      casimirDifference a b π σ (f x) := by
  simp only [chevalleyEilenbergDifferential_apply, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty, Fin.val_zero, pow_zero,
    one_smul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, add_zero]
  exact sum_wignerOperator_lieTensorRepresentation hsym π σ (f x)

/-- The Wigner homotopy preserves relative cochains. -/
theorem wignerHomotopy_mem_relativeCochains {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[R] b i + a i ⊗ₜ[R] ⁅x, b i⁆) = 0)
    (π : L →ₗ⁅R⁆ Module.End R V) (σ : L →ₗ⁅R⁆ Module.End R W) (k : LieSubalgebra R L)
    {q : ℕ} {f : L [⋀^Fin (q + 1)]→ₗ[R] V ⊗[R] W}
    (hf : f ∈ relativeCochains (lieTensorRepresentation π σ) k (q + 1)) :
    wignerHomotopy a b π σ q f ∈ relativeCochains (lieTensorRepresentation π σ) k q := by
  rw [mem_relativeCochains_iff] at hf ⊢
  refine ⟨fun x i hx => ?_, fun y hy x => ?_⟩
  · rw [wignerHomotopy_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hf.1 (Fin.cons (a l) x) i.succ (by rwa [Fin.cons_succ]), map_zero]
  · have hk : ∑ l, lieTensorRepresentation π σ y
          (wignerOperator π σ (b l) (f (Fin.cons (a l) x))) =
        ∑ l, wignerOperator π σ (b l) (lieTensorRepresentation π σ y (f (Fin.cons (a l) x))) -
          ∑ l, wignerOperator π σ (b l) (f (Fin.cons ⁅y, a l⁆ x)) := by
      have h := sum_lieTensorRepresentation_wignerOperator hinv π σ y (consLinearMap f x)
      simp only [consLinearMap_apply] at h
      rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← lie_skew, ← consLinearMap_apply f x (-⁅y, a l⁆), map_neg, map_neg,
        consLinearMap_apply]
    rw [wignerHomotopy_apply, map_sum, hk]
    simp only [hf.2 y hy, Fin.sum_univ_succ (n := q), Fin.cons_zero, Fin.cons_succ,
      Fin.update_cons_zero, ← Fin.cons_update, map_add, map_sum, Finset.sum_add_distrib,
      wignerHomotopy_apply, add_sub_cancel_left]
    exact Finset.sum_comm

/-- **Wigner's lemma.** If `Ω_π ⊗ 1 - 1 ⊗ Ω_σ` is bijective on `V ⊗ W`, then every relative
Lie algebra cohomology group `H^q(𝔤, 𝔨; V ⊗ W)` vanishes. -/
theorem subsingleton_relativeLieAlgebraCohomology_of_bijective {a b : ι → L}
    (hsym : ∑ i, a i ⊗ₜ[R] b i = ∑ i, b i ⊗ₜ[R] a i)
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[R] b i + a i ⊗ₜ[R] ⁅x, b i⁆) = 0)
    (π : L →ₗ⁅R⁆ Module.End R V) (σ : L →ₗ⁅R⁆ Module.End R W) (k : LieSubalgebra R L)
    (hD : Function.Bijective (casimirDifference a b π σ)) (q : ℕ) :
    Subsingleton (relativeLieAlgebraCohomology (lieTensorRepresentation π σ) k q) := by
  let E : Module.End R (V ⊗[R] W) :=
    ((LinearEquiv.ofBijective (casimirDifference a b π σ) hD).symm :
      V ⊗[R] W →ₗ[R] V ⊗[R] W)
  have hED : ∀ t, E (casimirDifference a b π σ t) = t := fun t =>
    LinearEquiv.ofBijective_symm_apply_apply _ t
  have hDE : ∀ t, casimirDifference a b π σ (E t) = t := fun t =>
    LinearEquiv.apply_ofBijective_symm_apply _ t
  have hE : ∀ y, E * lieTensorRepresentation π σ y = lieTensorRepresentation π σ y * E := by
    intro y
    refine LinearMap.ext fun t => hD.1 ?_
    have hc := LinearMap.congr_fun (casimirDifference_commute hinv π σ y) (E t)
    simp only [Module.End.mul_apply] at hc ⊢
    rw [hDE, hc, hDE]
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr ?_)
  rintro ⟨z, hz⟩ -
  have hz1 : z ∈ relativeCochains (lieTensorRepresentation π σ) k q :=
    (Submodule.mem_inf.mp hz).1
  have hz2 : chevalleyEilenbergDifferential (lieTensorRepresentation π σ) q z = 0 :=
    LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).2
  cases q with
  | zero =>
    have hz0 : z = 0 := by
      ext x
      have hid := wignerHomotopy_identity_zero hsym π σ z x
      simp only [hz2, Pi.zero_apply, map_zero, Finset.sum_const_zero] at hid
      rw [zero_apply, ← hED (z x), ← hid, map_zero]
    subst hz0
    exact Submodule.zero_mem _
  | succ q =>
    refine ⟨E.compAlternatingMap (wignerHomotopy a b π σ q z),
      compAlternatingMap_mem_relativeCochains _ k E (fun y _ => hE y)
        (wignerHomotopy_mem_relativeCochains hinv π σ k hz1), ?_⟩
    funext x
    rw [chevalleyEilenbergDifferential_compAlternatingMap _ E hE]
    have hid := wignerHomotopy_identity hsym hinv π σ q z x
    simp only [hz2, Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] at hid
    rw [hid, hED]

end Homotopy

end Langlands.Archimedean
