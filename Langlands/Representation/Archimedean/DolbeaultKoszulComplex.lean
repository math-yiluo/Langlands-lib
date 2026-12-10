import Langlands.Algebra.EnvelopingRightDerivative
import Langlands.Representation.Archimedean.DolbeaultCasimirHomotopy
import Langlands.Representation.Archimedean.ExteriorPowerDerivation

/-!
# The Koszul complex `U(𝔤) ⊗ Λ^• 𝔞 ⊗ E` and its contraction

Let `𝔤 = 𝔮 ⊕ 𝔞` be a finite-dimensional complex Lie algebra, with `𝔮` a Lie subalgebra and `𝔞` an
abelian subspace, and let `E` be a complex vector space. This file defines the Koszul complex
`KC_q = U(𝔤) ⊗ (Λ^q 𝔞 ⊗ E)` with the differential
`∂(x ⊗ y₀ ∧ ⋯ ∧ y_q ⊗ e) = Σ_i (−1)^i x yᵢ ⊗ y₀ ∧ ⋯ ŷᵢ ⋯ ∧ y_q ⊗ e`, and, from right derivative
data `(D, S)` (`EnvelopingRightDerivative`), the contraction
`κ(x ⊗ ω ⊗ e) = Σ D(S_q x)' ⊗ (D(S_q x)'' ∧ ω) ⊗ e`. It proves `∂∂ = 0`, `∂κ + κ∂ = 1` in positive
degrees, `∂κ = 1` on `U(𝔤) 𝔞 ⊗ Λ^0 𝔞 ⊗ E` in degree `0`, and the compatibility of `∂` and `κ` with
left multiplication, with Lie algebra endomorphisms and with derivations preserving `𝔮` and `𝔞`.
See `DolbeaultKoszulComplex.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.DolbeaultKoszul

open Langlands.Algebra.EnvelopingRightDerivative

attribute [local instance 100] LieRing.ofAssociativeRing

universe u uE

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-! ### Left multiplication and `U(𝔤)`-linear extension -/

section Ext

variable {W : Type*} [AddCommMonoid W] [Module ℂ W] {M : Type*} [AddCommMonoid M] [Module ℂ M]

variable (M) in
/-- Left multiplication by `x ∈ U(𝔤)` on the first factor of `U(𝔤) ⊗ M`. -/
def lmul (x : U) : U ⊗[ℂ] M →ₗ[ℂ] U ⊗[ℂ] M :=
  (LinearMap.mulLeft ℂ x).rTensor M

@[simp]
theorem lmul_tmul (x y : U) (m : M) : lmul M x (y ⊗ₜ m) = (x * y) ⊗ₜ m :=
  rfl

theorem lmul_lmul (x y : U) (t : U ⊗[ℂ] M) : lmul M x (lmul M y t) = lmul M (x * y) t := by
  induction t using TensorProduct.inductionOn with
  | tmul w m => simp [mul_assoc]
  | add t t' ht ht' => simp only [map_add, ht, ht']

theorem lmul_one (t : U ⊗[ℂ] M) : lmul M 1 t = t := by
  induction t using TensorProduct.inductionOn with
  | tmul w m => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

theorem lmul_add (x y : U) (t : U ⊗[ℂ] M) : lmul M (x + y) t = lmul M x t + lmul M y t := by
  induction t using TensorProduct.inductionOn with
  | tmul w m => simp [add_mul, TensorProduct.add_tmul]
  | add t t' ht ht' => simp only [map_add, ht, ht']; abel

theorem lmul_sub (x y : U) (t : U ⊗[ℂ] M) : lmul M (x - y) t = lmul M x t - lmul M y t := by
  induction t using TensorProduct.inductionOn with
  | tmul w m => simp [sub_mul, TensorProduct.sub_tmul]
  | add t t' ht ht' => simp only [map_add, ht, ht']; abel

theorem lmul_smul (c : ℂ) (x : U) (t : U ⊗[ℂ] M) : lmul M (c • x) t = c • lmul M x t := by
  induction t using TensorProduct.inductionOn with
  | tmul w m => simp [TensorProduct.smul_tmul']
  | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]

/-- The `U(𝔤)`-linear extension `x ⊗ w ↦ x · θ(w)` of a linear map `θ : W → U(𝔤) ⊗ M`. -/
def ext (θ : W →ₗ[ℂ] U ⊗[ℂ] M) : U ⊗[ℂ] W →ₗ[ℂ] U ⊗[ℂ] M :=
  TensorProduct.lift
    (((LinearMap.llcomp ℂ W _ _).flip θ) ∘ₗ (LinearMap.rTensorHom M ∘ₗ LinearMap.mul ℂ U))

@[simp]
theorem ext_tmul (θ : W →ₗ[ℂ] U ⊗[ℂ] M) (x : U) (w : W) : ext θ (x ⊗ₜ w) = lmul M x (θ w) :=
  rfl

theorem ext_one_tmul (θ : W →ₗ[ℂ] U ⊗[ℂ] M) (w : W) : ext θ (1 ⊗ₜ w) = θ w := by
  rw [ext_tmul, lmul_one]

theorem ext_lmul (θ : W →ₗ[ℂ] U ⊗[ℂ] M) (x : U) (t : U ⊗[ℂ] W) :
    ext θ (lmul W x t) = lmul M x (ext θ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul w m => simp [lmul_lmul]
  | add t t' ht ht' => simp only [map_add, ht, ht']

end Ext

/-! ### The Koszul complex -/

variable (A : Submodule ℂ L) (E : Type uE) [AddCommGroup E] [Module ℂ E]

/-- The Koszul complex in degree `q`: `U(𝔤) ⊗ (Λ^q 𝔞 ⊗ E)`. -/
abbrev KC (q : ℕ) : Type _ :=
  U ⊗[ℂ] (⋀[ℂ]^q A ⊗[ℂ] E)

/-- `ι` restricted to `𝔞`, as a linear map. -/
def ιA : A →ₗ[ℂ] U :=
  (UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U).toLinearMap ∘ₗ A.subtype

/-- Right multiplication by `ι(y)` on the first factor of `U(𝔤) ⊗ M`, linear in `y ∈ 𝔞`. -/
def rmulA (M : Type*) [AddCommMonoid M] [Module ℂ M] : A →ₗ[ℂ] Module.End ℂ (U ⊗[ℂ] M) :=
  LinearMap.rTensorHom M ∘ₗ (LinearMap.mul ℂ U).flip ∘ₗ ιA A

@[simp]
theorem rmulA_tmul {M : Type*} [AddCommMonoid M] [Module ℂ M] (y : A) (x : U) (m : M) :
    rmulA A M y (x ⊗ₜ m) = (x * ι (y : L)) ⊗ₜ m :=
  rfl

/-- `∂` on the generators, without `E`: `y₀ ∧ ⋯ ∧ y_q ↦ Σ_i (−1)^i yᵢ ⊗ y₀ ∧ ⋯ ŷᵢ ⋯ ∧ y_q`. -/
def bdryΛ (q : ℕ) : ⋀[ℂ]^(q + 1) A →ₗ[ℂ] U ⊗[ℂ] ⋀[ℂ]^q A :=
  exteriorPower.alternatingMapLinearEquiv
    (wedgeOperator (rmulA A (⋀[ℂ]^q A))
      ((TensorProduct.mk ℂ U (⋀[ℂ]^q A) 1).compAlternatingMap (exteriorPower.ιMulti ℂ q)))

theorem bdryΛ_ιMulti (q : ℕ) (Y : Fin (q + 1) → A) :
    bdryΛ A q (exteriorPower.ιMulti ℂ (q + 1) Y) =
      ∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        (ι (Y i : L) ⊗ₜ exteriorPower.ιMulti ℂ q (Fin.removeNth i Y)) := by
  rw [bdryΛ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, wedgeOperator_apply]
  simp only [rmulA_tmul, LinearMap.compAlternatingMap_apply, TensorProduct.mk_apply, one_mul]

/-- `∂` on the generators: `Λ^{q+1} 𝔞 ⊗ E → KC_q`. -/
def bdryGen (q : ℕ) : ⋀[ℂ]^(q + 1) A ⊗[ℂ] E →ₗ[ℂ] KC A E q :=
  (TensorProduct.assoc ℂ U (⋀[ℂ]^q A) E).toLinearMap ∘ₗ (bdryΛ A q).rTensor E

theorem bdryGen_ιMulti (q : ℕ) (Y : Fin (q + 1) → A) (e : E) :
    bdryGen A E q (exteriorPower.ιMulti ℂ (q + 1) Y ⊗ₜ e) =
      ∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        (ι (Y i : L) ⊗ₜ (exteriorPower.ιMulti ℂ q (Fin.removeNth i Y) ⊗ₜ e)) := by
  simp only [bdryGen, LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
    bdryΛ_ιMulti, TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.smul_tmul',
    TensorProduct.assoc_tmul]

/-- **The Koszul differential** `∂ : KC_{q+1} → KC_q`. -/
def bdry (q : ℕ) : KC A E (q + 1) →ₗ[ℂ] KC A E q :=
  ext (W := ⋀[ℂ]^(q + 1) A ⊗[ℂ] E) (M := ⋀[ℂ]^q A ⊗[ℂ] E) (bdryGen A E q)

theorem bdry_tmul_ιMulti (q : ℕ) (x : U) (Y : Fin (q + 1) → A) (e : E) :
    bdry A E q (x ⊗ₜ (exteriorPower.ιMulti ℂ (q + 1) Y ⊗ₜ e)) =
      ∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        ((x * ι (Y i : L)) ⊗ₜ (exteriorPower.ιMulti ℂ q (Fin.removeNth i Y) ⊗ₜ e)) := by
  rw [bdry, ext_tmul, bdryGen_ιMulti, map_sum]
  simp only [map_zsmul, lmul_tmul]

theorem bdry_lmul (q : ℕ) (x : U) (t : KC A E (q + 1)) :
    bdry A E q (lmul (⋀[ℂ]^(q + 1) A ⊗[ℂ] E) x t) =
      lmul (⋀[ℂ]^q A ⊗[ℂ] E) x (bdry A E q t) := by
  unfold bdry
  exact ext_lmul (bdryGen A E q) x t

variable {A E} in
/-- Linear maps out of `KC_q` agreeing on `x ⊗ (y₁ ∧ ⋯ ∧ y_q ⊗ e)` are equal. -/
theorem kc_ext {q : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : KC A E q →ₗ[ℂ] M}
    (h : ∀ (x : U) (Y : Fin q → A) (e : E),
      f (x ⊗ₜ (exteriorPower.ιMulti ℂ q Y ⊗ₜ e)) = g (x ⊗ₜ (exteriorPower.ιMulti ℂ q Y ⊗ₜ e))) :
    f = g := by
  refine TensorProduct.ext' fun x w => ?_
  induction w using TensorProduct.inductionOn with
  | tmul ω e =>
    have hω : f ∘ₗ TensorProduct.mk ℂ U (⋀[ℂ]^q A ⊗[ℂ] E) x ∘ₗ
          (TensorProduct.mk ℂ (⋀[ℂ]^q A) E).flip e =
        g ∘ₗ TensorProduct.mk ℂ U (⋀[ℂ]^q A ⊗[ℂ] E) x ∘ₗ
          (TensorProduct.mk ℂ (⋀[ℂ]^q A) E).flip e := by
      refine exteriorPower.linearMap_ext ?_
      ext Y
      exact h x Y e
    exact LinearMap.congr_fun hω ω
  | add w w' hw hw' => rw [TensorProduct.tmul_add, map_add, map_add, hw, hw']

/-! ### `∂ ∂ = 0` -/

/-- `Y ↦ x ⊗ (y₁ ∧ ⋯ ∧ y_q ⊗ e)`, as an alternating map. -/
def gen (q : ℕ) (x : U) (e : E) : A [⋀^Fin q]→ₗ[ℂ] KC A E q :=
  (TensorProduct.mk ℂ U (⋀[ℂ]^q A ⊗[ℂ] E) x ∘ₗ
    (TensorProduct.mk ℂ (⋀[ℂ]^q A) E).flip e).compAlternatingMap (exteriorPower.ιMulti ℂ q)

theorem gen_apply (q : ℕ) (x : U) (e : E) (Y : Fin q → A) :
    gen A E q x e Y = x ⊗ₜ (exteriorPower.ιMulti ℂ q Y ⊗ₜ e) :=
  rfl

theorem bdry_gen (q : ℕ) (x : U) (e : E) :
    (bdry A E q).compAlternatingMap (gen A E (q + 1) x e) =
      wedgeOperator (rmulA A (⋀[ℂ]^q A ⊗[ℂ] E)) (gen A E q x e) := by
  ext Y
  rw [LinearMap.compAlternatingMap_apply, gen_apply, bdry_tmul_ιMulti, wedgeOperator_apply]
  simp only [gen_apply, rmulA_tmul]

variable {A}

theorem ι_mul_ι_comm (hA : ∀ y ∈ A, ∀ y' ∈ A, ⁅y, y'⁆ = 0) {y y' : L} (hy : y ∈ A)
    (hy' : y' ∈ A) : ι y * ι y' = ι y' * ι y := by
  have h := ι_lie (L := L) y y'
  rw [hA y hy y' hy', map_zero] at h
  exact sub_eq_zero.mp h.symm

theorem rmulA_mul_comm (hA : ∀ y ∈ A, ∀ y' ∈ A, ⁅y, y'⁆ = 0) (M : Type*) [AddCommMonoid M]
    [Module ℂ M] (y y' : A) : rmulA A M y * rmulA A M y' = rmulA A M y' * rmulA A M y := by
  refine TensorProduct.ext' fun x m => ?_
  simp only [Module.End.mul_apply, rmulA_tmul, mul_assoc, ι_mul_ι_comm hA y'.2 y.2]

theorem bdry_rmulA (hA : ∀ y ∈ A, ∀ y' ∈ A, ⁅y, y'⁆ = 0) (q : ℕ) (y : A)
    (t : KC A E (q + 1)) :
    bdry A E q (rmulA A (⋀[ℂ]^(q + 1) A ⊗[ℂ] E) y t) =
      rmulA A (⋀[ℂ]^q A ⊗[ℂ] E) y (bdry A E q t) := by
  have key : bdry A E q ∘ₗ rmulA A (⋀[ℂ]^(q + 1) A ⊗[ℂ] E) y =
      rmulA A (⋀[ℂ]^q A ⊗[ℂ] E) y ∘ₗ bdry A E q := by
    refine kc_ext fun x Y e => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, rmulA_tmul, bdry_tmul_ιMulti, map_sum,
      map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, mul_assoc, ι_mul_ι_comm hA y.2 (Y i).2]
  exact LinearMap.congr_fun key t

/-- **`∂ ∂ = 0`** (for abelian `𝔞`). -/
theorem bdry_bdry (hA : ∀ y ∈ A, ∀ y' ∈ A, ⁅y, y'⁆ = 0) (q : ℕ) (t : KC A E (q + 2)) :
    bdry A E q (bdry A E (q + 1) t) = 0 := by
  have h2 : ∀ (x : U) (e : E) (Z : Fin (q + 1) → A), bdry A E q (gen A E (q + 1) x e Z) =
      wedgeOperator (rmulA A (⋀[ℂ]^q A ⊗[ℂ] E)) (gen A E q x e) Z := fun x e Z => by
    rw [← LinearMap.compAlternatingMap_apply, bdry_gen]
  have key : bdry A E q ∘ₗ bdry A E (q + 1) = 0 := by
    refine kc_ext fun x Y e => ?_
    rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, ← gen_apply,
      ← LinearMap.compAlternatingMap_apply, bdry_gen, wedgeOperator_apply, map_sum]
    simp only [map_zsmul, bdry_rmulA E hA, h2]
    rw [← wedgeOperator_apply (rmulA A (⋀[ℂ]^q A ⊗[ℂ] E))
      (wedgeOperator (rmulA A (⋀[ℂ]^q A ⊗[ℂ] E)) (gen A E q x e)) Y,
      wedgeOperator_wedgeOperator_of_commute _ (rmulA_mul_comm hA _)]
    rfl
  exact LinearMap.congr_fun key t

variable (A)

/-! ### Wedge multiplication and the contraction -/

/-- Wedge with `y ∈ 𝔞` on the left, `ω ↦ y ∧ ω`, linear in `y`. -/
def wedgeL (q : ℕ) : A →ₗ[ℂ] ⋀[ℂ]^q A →ₗ[ℂ] ⋀[ℂ]^(q + 1) A :=
  (exteriorPower.alternatingMapLinearEquiv (R := ℂ) (n := q) (M := A)
      (N := ⋀[ℂ]^(q + 1) A)).toLinearMap ∘ₗ
    AlternatingMap.curryLeftLinearMap (exteriorPower.ιMulti ℂ (q + 1))

theorem wedgeL_ιMulti (q : ℕ) (y : A) (Y : Fin q → A) :
    wedgeL A q y (exteriorPower.ιMulti ℂ q Y) =
      exteriorPower.ιMulti ℂ (q + 1) (Fin.cons y Y) := by
  simp only [wedgeL, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    AlternatingMap.curryLeftLinearMap_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.curryLeft_apply_apply]
  rfl

/-- `(u ⊗ y, ω ⊗ e) ↦ u ⊗ ((y ∧ ω) ⊗ e)`. -/
def wedgeMul (q : ℕ) : U ⊗[ℂ] A →ₗ[ℂ] (⋀[ℂ]^q A ⊗[ℂ] E) →ₗ[ℂ] KC A E (q + 1) :=
  TensorProduct.lift
    ((LinearMap.llcomp ℂ (⋀[ℂ]^q A ⊗[ℂ] E) (⋀[ℂ]^(q + 1) A ⊗[ℂ] E) (KC A E (q + 1)) ∘ₗ
        TensorProduct.mk ℂ U (⋀[ℂ]^(q + 1) A ⊗[ℂ] E)).compl₂
      (LinearMap.rTensorHom E ∘ₗ wedgeL A q))

theorem wedgeMul_tmul (q : ℕ) (u : U) (y : A) (w : ⋀[ℂ]^q A ⊗[ℂ] E) :
    wedgeMul A E q (u ⊗ₜ y) w = u ⊗ₜ ((wedgeL A q y).rTensor E w) :=
  rfl

theorem wedgeMul_tmul_ιMulti (q : ℕ) (u : U) (y : A) (Y : Fin q → A) (e : E) :
    wedgeMul A E q (u ⊗ₜ y) (exteriorPower.ιMulti ℂ q Y ⊗ₜ e) =
      u ⊗ₜ (exteriorPower.ιMulti ℂ (q + 1) (Fin.cons y Y) ⊗ₜ e) := by
  rw [wedgeMul_tmul, LinearMap.rTensor_tmul, wedgeL_ιMulti]

theorem removeNth_succ_cons {β : Type*} {n : ℕ} (y : β) (Y : Fin (n + 1) → β) (j : Fin (n + 1)) :
    Fin.removeNth j.succ (Fin.cons y Y : Fin (n + 2) → β) = Fin.cons y (Fin.removeNth j Y) :=
  Fin.cons_comp_succ_succAbove y Y j

/-- `∂ (t ∧ ω) = (Σ t) ω − Σ_j (−1)^j (t yⱼ) ∧ ω̂ⱼ` in degree `q + 2`. -/
theorem bdry_wedgeMul_succ (q : ℕ) (t : U ⊗[ℂ] A) (Y : Fin (q + 1) → A) (e : E) :
    bdry A E (q + 1) (wedgeMul A E (q + 1) t (exteriorPower.ιMulti ℂ (q + 1) Y ⊗ₜ e)) =
      mulMap A t ⊗ₜ (exteriorPower.ιMulti ℂ (q + 1) Y ⊗ₜ e) -
        ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
          wedgeMul A E q ((LinearMap.mulRight ℂ (ι (Y j : L))).rTensor A t)
            (exteriorPower.ιMulti ℂ q (Fin.removeNth j Y) ⊗ₜ e) := by
  induction t using TensorProduct.inductionOn with
  | tmul u y =>
    rw [wedgeMul_tmul_ιMulti, bdry_tmul_ιMulti, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero, one_smul,
      Fin.cons_succ, Fin.val_succ, pow_succ, mulMap_tmul, LinearMap.rTensor_tmul,
      LinearMap.mulRight_apply, wedgeMul_tmul_ιMulti, removeNth_succ_cons, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  | add t t' ht ht' =>
    simp only [map_add, LinearMap.add_apply, ht, ht', TensorProduct.add_tmul, smul_add,
      Finset.sum_add_distrib]
    abel

/-- `∂ (t ∧ 1) = (Σ t) ⊗ 1` in degree `1`. -/
theorem bdry_wedgeMul_zero (t : U ⊗[ℂ] A) (Y : Fin 0 → A) (e : E) :
    bdry A E 0 (wedgeMul A E 0 t (exteriorPower.ιMulti ℂ 0 Y ⊗ₜ e)) =
      mulMap A t ⊗ₜ (exteriorPower.ιMulti ℂ 0 Y ⊗ₜ e) := by
  induction t using TensorProduct.inductionOn with
  | tmul u y =>
    rw [wedgeMul_tmul_ιMulti, bdry_tmul_ιMulti, Fin.sum_univ_one]
    simp only [Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero, one_smul,
      mulMap_tmul]
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht', TensorProduct.add_tmul]

theorem ιMulti_cons_removeNth {q : ℕ} (Y : Fin (q + 1) → A) (j : Fin (q + 1)) :
    ((-1 : ℤ) ^ (j : ℕ)) • exteriorPower.ιMulti ℂ (q + 1) (Fin.cons (Y j) (Fin.removeNth j Y)) =
      exteriorPower.ιMulti ℂ (q + 1) Y := by
  have h := AlternatingMap.neg_one_pow_smul_map_insertNth (exteriorPower.ιMulti ℂ (q + 1)) j (Y j)
    (Fin.removeNth j Y)
  rw [Fin.insertNth_self_removeNth] at h
  change _ • exteriorPower.ιMulti ℂ (q + 1) (Matrix.vecCons (Y j) (Fin.removeNth j Y)) = _
  rw [← h, smul_smul, ← pow_add, Even.neg_one_pow ⟨j, rfl⟩, one_smul]

variable {A} {Q : LieSubalgebra ℂ L}

variable {E} in
/-- Linear maps out of `Λ^q 𝔞 ⊗ E` agreeing on `y₁ ∧ ⋯ ∧ y_q ⊗ e` are equal. -/
theorem lam_ext {q : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : ⋀[ℂ]^q A ⊗[ℂ] E →ₗ[ℂ] M}
    (h : ∀ (Y : Fin q → A) (e : E),
      f (exteriorPower.ιMulti ℂ q Y ⊗ₜ e) = g (exteriorPower.ιMulti ℂ q Y ⊗ₜ e)) :
    f = g := by
  refine TensorProduct.ext' fun ω e => ?_
  have hω : f ∘ₗ (TensorProduct.mk ℂ (⋀[ℂ]^q A) E).flip e =
      g ∘ₗ (TensorProduct.mk ℂ (⋀[ℂ]^q A) E).flip e := by
    refine exteriorPower.linearMap_ext ?_
    ext Y
    exact h Y e
  exact LinearMap.congr_fun hω ω

/-- **The contraction** `κ : KC_q → KC_{q+1}`, `x ⊗ ω ⊗ e ↦ Σ D(S_q x)' ⊗ (D(S_q x)'' ∧ ω) ⊗ e`. -/
def contr (R : RightDerivativeData Q A) (q : ℕ) : KC A E q →ₗ[ℂ] KC A E (q + 1) :=
  TensorProduct.lift (wedgeMul A E q ∘ₗ R.D ∘ₗ R.S q)

theorem contr_tmul (R : RightDerivativeData Q A) (q : ℕ) (x : U) (w : ⋀[ℂ]^q A ⊗[ℂ] E) :
    contr E R q (x ⊗ₜ w) = wedgeMul A E q (R.D (R.S q x)) w :=
  rfl

/-- **`∂ κ + κ ∂ = 1`** on `KC_{q+1}`. -/
theorem bdry_contr_add_contr_bdry (R : RightDerivativeData Q A) (hQA : Q.toSubmodule ⊔ A = ⊤)
    (hA : ∀ y ∈ A, ∀ y' ∈ A, ⁅y, y'⁆ = 0) (q : ℕ) (t : KC A E (q + 1)) :
    bdry A E (q + 1) (contr E R (q + 1) t) + contr E R q (bdry A E q t) = t := by
  have key : bdry A E (q + 1) ∘ₗ contr E R (q + 1) + contr E R q ∘ₗ bdry A E q =
      LinearMap.id := by
    refine kc_ext fun x Y e => ?_
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
    rw [contr_tmul, bdry_wedgeMul_succ, bdry_tmul_ιMulti, map_sum]
    simp only [map_zsmul, contr_tmul, R.S_right, R.D_right, map_add, LinearMap.add_apply,
      smul_add, Finset.sum_add_distrib, wedgeMul_tmul_ιMulti]
    have hj : ∀ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        (R.S (q + 1) x ⊗ₜ[ℂ] (exteriorPower.ιMulti ℂ (q + 1) (Fin.cons (Y j) (Fin.removeNth j Y))
          ⊗ₜ[ℂ] e) : KC A E (q + 1)) =
        R.S (q + 1) x ⊗ₜ (exteriorPower.ιMulti ℂ (q + 1) Y ⊗ₜ e) := fun j => by
      rw [← ιMulti_cons_removeNth A Y j, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    have hsum : ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        (R.S (q + 1) x ⊗ₜ[ℂ] (exteriorPower.ιMulti ℂ (q + 1) (Fin.cons (Y j) (Fin.removeNth j Y))
          ⊗ₜ[ℂ] e) : KC A E (q + 1)) =
        (((q + 1 : ℕ) : ℂ) • R.S (q + 1) x) ⊗ₜ (exteriorPower.ιMulti ℂ (q + 1) Y ⊗ₜ e) := by
      rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, TensorProduct.smul_tmul', Nat.cast_smul_eq_nsmul]
    have habel : ∀ a b c : KC A E (q + 1), a - b + (b + c) = a + c := fun a b c => by abel
    rw [hsum, habel, ← TensorProduct.add_tmul, R.euler hQA hA x (Nat.succ_ne_zero q)]
  exact LinearMap.congr_fun key t

/-- **`∂ κ = 1`** on `U(𝔤) 𝔞 ⊗ Λ^0 𝔞 ⊗ E` in degree `0`. -/
theorem bdry_contr_zero (R : RightDerivativeData Q A) (hQA : Q.toSubmodule ⊔ A = ⊤)
    (hA : ∀ y ∈ A, ∀ y' ∈ A, ⁅y, y'⁆ = 0) {x : U}
    (hx : x ∈ Submodule.span U ((UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U) '' (A : Set L)))
    (w : ⋀[ℂ]^0 A ⊗[ℂ] E) :
    bdry A E 0 (contr E R 0 (x ⊗ₜ w)) = x ⊗ₜ w := by
  have key : bdry A E 0 ∘ₗ contr E R 0 ∘ₗ TensorProduct.mk ℂ U (⋀[ℂ]^0 A ⊗[ℂ] E) x =
      TensorProduct.mk ℂ U (⋀[ℂ]^0 A ⊗[ℂ] E) x := lam_ext fun Y e => by
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply]
    rw [contr_tmul, bdry_wedgeMul_zero, R.euler_zero hQA hA hx]
  exact LinearMap.congr_fun key w

/-! ### Equivariance of `∂` and `κ` -/

section Equivariance

variable (R : RightDerivativeData Q A)

variable {E} in
theorem tmul_eq_lmul_one {q : ℕ} (x : U) (w : ⋀[ℂ]^q A ⊗[ℂ] E) :
    (x ⊗ₜ w : KC A E q) = lmul (⋀[ℂ]^q A ⊗[ℂ] E) x (1 ⊗ₜ w) := by
  rw [lmul_tmul, mul_one]

theorem wedgeMul_rTensor_mulLeft (q : ℕ) (u : U) (t : U ⊗[ℂ] A) (w : ⋀[ℂ]^q A ⊗[ℂ] E) :
    wedgeMul A E q ((LinearMap.mulLeft ℂ u).rTensor A t) w =
      lmul (⋀[ℂ]^(q + 1) A ⊗[ℂ] E) u (wedgeMul A E q t w) := by
  induction t using TensorProduct.inductionOn with
  | tmul v y =>
    rw [LinearMap.rTensor_tmul, wedgeMul_tmul, wedgeMul_tmul, lmul_tmul, LinearMap.mulLeft_apply]
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']

/-- `κ` is linear for left multiplication by `𝔮`. -/
theorem contr_lmul (q : ℕ) {a : L} (ha : a ∈ Q) (t : KC A E q) :
    contr E R q (lmul (⋀[ℂ]^q A ⊗[ℂ] E) (ι a) t) =
      lmul (⋀[ℂ]^(q + 1) A ⊗[ℂ] E) (ι a) (contr E R q t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [lmul_tmul, contr_tmul, contr_tmul, R.S_left q a ha, R.D_left a ha,
      wedgeMul_rTensor_mulLeft]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-! #### Derivations -/

variable (X : L) (hXA : ∀ y ∈ A, ⁅X, y⁆ ∈ A) (f : Module.End ℂ E)

/-- `ad X` restricted to `𝔞`, for `X` with `[X, 𝔞] ⊆ 𝔞`. -/
def adA : Module.End ℂ A :=
  (LieAlgebra.ad ℂ L X : Module.End ℂ L).restrict (fun y hy => by simpa using hXA y hy)

@[simp]
theorem coe_adA_apply (y : A) : (adA X hXA y : L) = ⁅X, (y : L)⁆ :=
  rfl

/-- The derivation `D_Λ ⊗ 1 + 1 ⊗ f` of `Λ^q 𝔞 ⊗ E` defined by `ad X` and `f`. -/
def derLam (q : ℕ) : Module.End ℂ (⋀[ℂ]^q A ⊗[ℂ] E) :=
  (exteriorPowerDerivation q (adA X hXA)).rTensor E + f.lTensor (⋀[ℂ]^q A)

theorem derLam_ιMulti (q : ℕ) (Y : Fin q → A) (e : E) :
    derLam E X hXA f q (exteriorPower.ιMulti ℂ q Y ⊗ₜ e) =
      (∑ i, exteriorPower.ιMulti ℂ q (Function.update Y i (adA X hXA (Y i)))) ⊗ₜ e +
        exteriorPower.ιMulti ℂ q Y ⊗ₜ f e := by
  rw [derLam, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    exteriorPowerDerivation_apply_ιMulti]

/-- The part `ad X ⊗ 1 + 1 ⊗ D_Λ ⊗ 1` of the diagonal derivation of `KC_q`. -/
def derA (q : ℕ) : Module.End ℂ (KC A E q) :=
  (envAd X).rTensor (⋀[ℂ]^q A ⊗[ℂ] E) +
    ((exteriorPowerDerivation q (adA X hXA)).rTensor E).lTensor U

/-- The diagonal derivation `ad X ⊗ 1 + 1 ⊗ (D_Λ ⊗ 1 + 1 ⊗ f)` of `KC_q`. -/
def diagDer (q : ℕ) : Module.End ℂ (KC A E q) :=
  (envAd X).rTensor (⋀[ℂ]^q A ⊗[ℂ] E) + (derLam E X hXA f q).lTensor U

theorem diagDer_tmul (q : ℕ) (x : U) (w : ⋀[ℂ]^q A ⊗[ℂ] E) :
    diagDer E X hXA f q (x ⊗ₜ w) = envAd X x ⊗ₜ w + x ⊗ₜ derLam E X hXA f q w := by
  rw [diagDer, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

theorem diagDer_eq_derA_add (q : ℕ) :
    diagDer E X hXA f q = derA E X hXA q + (f.lTensor (⋀[ℂ]^q A)).lTensor U := by
  rw [diagDer, derA, derLam, LinearMap.lTensor_add, add_assoc]

theorem envAd_mul (y x : U) : envAd X (y * x) = envAd X y * x + y * envAd X x := by
  simp only [envAd_apply]
  noncomm_ring

/-- The diagonal derivation is a derivation for left multiplication. -/
theorem diagDer_lmul (q : ℕ) (y : U) (t : KC A E q) :
    diagDer E X hXA f q (lmul (⋀[ℂ]^q A ⊗[ℂ] E) y t) =
      lmul (⋀[ℂ]^q A ⊗[ℂ] E) (envAd X y) t +
        lmul (⋀[ℂ]^q A ⊗[ℂ] E) y (diagDer E X hXA f q t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    simp only [lmul_tmul, diagDer_tmul, map_add, envAd_mul, TensorProduct.add_tmul]
    abel
  | add t t' ht ht' => simp only [map_add, ht, ht']; abel

theorem derA_rmulA (q : ℕ) (y : A) :
    derA E X hXA q * rmulA A (⋀[ℂ]^q A ⊗[ℂ] E) y =
      rmulA A (⋀[ℂ]^q A ⊗[ℂ] E) (adA X hXA y) +
        rmulA A (⋀[ℂ]^q A ⊗[ℂ] E) y * derA E X hXA q := by
  refine TensorProduct.ext' fun x w => ?_
  simp only [derA, Module.End.mul_apply, LinearMap.add_apply, rmulA_tmul, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, envAd_mul_ι, coe_adA_apply, map_add, TensorProduct.add_tmul]
  abel

theorem diagDer_bdry_one (q : ℕ) (w : ⋀[ℂ]^(q + 1) A ⊗[ℂ] E) :
    diagDer E X hXA f q (bdry A E q (1 ⊗ₜ w)) =
      bdry A E q (1 ⊗ₜ derLam E X hXA f (q + 1) w) := by
  have key : diagDer E X hXA f q ∘ₗ bdry A E q ∘ₗ TensorProduct.mk ℂ U _ 1 =
      bdry A E q ∘ₗ TensorProduct.mk ℂ U _ 1 ∘ₗ derLam E X hXA f (q + 1) := by
    refine lam_ext fun Y e => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply]
    rw [derLam_ιMulti, TensorProduct.tmul_add, map_add, diagDer_eq_derA_add, LinearMap.add_apply]
    congr 1
    · have hF := apply_wedgeOperator_eq_argumentDerivation (rmulA A (⋀[ℂ]^q A ⊗[ℂ] E))
        (adA X hXA) (derA E X hXA q) (derA_rmulA E X hXA q) (gen A E q 1 e) (fun Y' => by
          rw [argumentDerivation_apply, gen_apply, derA, LinearMap.add_apply,
            LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
            exteriorPowerDerivation_apply_ιMulti]
          simp only [envAd_apply, mul_one, one_mul, sub_self, TensorProduct.zero_tmul, zero_add,
            TensorProduct.sum_tmul, TensorProduct.tmul_sum, gen_apply]) Y
      rw [← bdry_gen, LinearMap.compAlternatingMap_apply, gen_apply] at hF
      rw [hF, argumentDerivation_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.compAlternatingMap_apply, gen_apply]
    · rw [bdry_tmul_ιMulti, bdry_tmul_ιMulti, map_sum]
      simp only [map_zsmul, LinearMap.lTensor_tmul]
  exact LinearMap.congr_fun key w

/-- `∂` commutes with the diagonal derivation. -/
theorem bdry_diagDer (q : ℕ) (t : KC A E (q + 1)) :
    bdry A E q (diagDer E X hXA f (q + 1) t) = diagDer E X hXA f q (bdry A E q t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [diagDer_tmul, map_add, tmul_eq_lmul_one (envAd X x), tmul_eq_lmul_one x,
      tmul_eq_lmul_one x w, bdry_lmul, bdry_lmul, bdry_lmul, diagDer_lmul, diagDer_bdry_one]
  | add t t' ht ht' => simp only [map_add, ht, ht']

theorem wedgeMul_diagDer (q : ℕ) (t : U ⊗[ℂ] A) (w : ⋀[ℂ]^q A ⊗[ℂ] E) :
    diagDer E X hXA f (q + 1) (wedgeMul A E q t w) =
      wedgeMul A E q ((envAd X).rTensor A t + (adA X hXA).lTensor U t) w +
        wedgeMul A E q t (derLam E X hXA f q w) := by
  induction t using TensorProduct.inductionOn with
  | tmul u y =>
    have key : diagDer E X hXA f (q + 1) ∘ₗ wedgeMul A E q (u ⊗ₜ y) =
        wedgeMul A E q ((envAd X).rTensor A (u ⊗ₜ y) + (adA X hXA).lTensor U (u ⊗ₜ y)) +
          wedgeMul A E q (u ⊗ₜ y) ∘ₗ derLam E X hXA f q := by
      refine lam_ext fun Y e => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, wedgeMul_tmul_ιMulti,
        diagDer_tmul, derLam_ιMulti, TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_add,
        TensorProduct.tmul_sum]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
      abel
    exact LinearMap.congr_fun key w
  | add t t' ht ht' =>
    simp only [map_add, LinearMap.add_apply, ht, ht']
    abel

/-- `κ` commutes with the diagonal derivation, for `X` with `[X, 𝔮] ⊆ 𝔮` and `[X, 𝔞] ⊆ 𝔞`. -/
theorem contr_diagDer (hQA : Q.toSubmodule ⊔ A = ⊤) (hXQ : ∀ a ∈ Q, ⁅X, a⁆ ∈ Q) (q : ℕ)
    (t : KC A E q) :
    contr E R q (diagDer E X hXA f q t) = diagDer E X hXA f (q + 1) (contr E R q t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [diagDer_tmul, map_add, contr_tmul, contr_tmul, contr_tmul, R.S_envAd hQA X hXQ hXA,
      R.D_envAd hQA X hXQ hXA, wedgeMul_diagDer]
    rfl
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-! #### Automorphisms -/

variable (φ : L →ₗ⁅ℂ⁆ L) (hφA : ∀ y ∈ A, φ y ∈ A) (g : E →ₗ[ℂ] E)

/-- `φ` restricted to `𝔞`. -/
def restrictA : A →ₗ[ℂ] A :=
  φ.toLinearMap.restrict hφA

@[simp]
theorem coe_restrictA_apply (y : A) : (restrictA φ hφA y : L) = φ y :=
  rfl

/-- `Λ^q φ ⊗ g` on `Λ^q 𝔞 ⊗ E`. -/
def mapLam (q : ℕ) : (⋀[ℂ]^q A ⊗[ℂ] E) →ₗ[ℂ] (⋀[ℂ]^q A ⊗[ℂ] E) :=
  TensorProduct.map (exteriorPower.map q (restrictA φ hφA)) g

theorem mapLam_ιMulti (q : ℕ) (Y : Fin q → A) (e : E) :
    mapLam E φ hφA g q (exteriorPower.ιMulti ℂ q Y ⊗ₜ e) =
      exteriorPower.ιMulti ℂ q (restrictA φ hφA ∘ Y) ⊗ₜ g e := by
  rw [mapLam, TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti]

/-- The diagonal map `φ ⊗ Λ^q φ ⊗ g` of `KC_q`. -/
def diagMap (q : ℕ) : KC A E q →ₗ[ℂ] KC A E q :=
  TensorProduct.map (envMap φ).toLinearMap (mapLam E φ hφA g q)

theorem diagMap_tmul (q : ℕ) (x : U) (w : ⋀[ℂ]^q A ⊗[ℂ] E) :
    diagMap E φ hφA g q (x ⊗ₜ w) = envMap φ x ⊗ₜ mapLam E φ hφA g q w :=
  rfl

theorem diagMap_lmul (q : ℕ) (y : U) (t : KC A E q) :
    diagMap E φ hφA g q (lmul (⋀[ℂ]^q A ⊗[ℂ] E) y t) =
      lmul (⋀[ℂ]^q A ⊗[ℂ] E) (envMap φ y) (diagMap E φ hφA g q t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w => rw [lmul_tmul, diagMap_tmul, diagMap_tmul, lmul_tmul, map_mul]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- `∂` commutes with the diagonal map. -/
theorem bdry_diagMap (q : ℕ) (t : KC A E (q + 1)) :
    bdry A E q (diagMap E φ hφA g (q + 1) t) = diagMap E φ hφA g q (bdry A E q t) := by
  have key : bdry A E q ∘ₗ diagMap E φ hφA g (q + 1) = diagMap E φ hφA g q ∘ₗ bdry A E q := by
    refine kc_ext fun x Y e => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, diagMap_tmul, mapLam_ιMulti,
      bdry_tmul_ιMulti, map_sum, map_zsmul, map_mul, envMap_ι, coe_restrictA_apply,
      Function.comp_apply]
    rfl
  exact LinearMap.congr_fun key t

theorem wedgeMul_diagMap (q : ℕ) (t : U ⊗[ℂ] A) (w : ⋀[ℂ]^q A ⊗[ℂ] E) :
    diagMap E φ hφA g (q + 1) (wedgeMul A E q t w) =
      wedgeMul A E q (TensorProduct.map (envMap φ).toLinearMap (restrictA φ hφA) t)
        (mapLam E φ hφA g q w) := by
  induction t using TensorProduct.inductionOn with
  | tmul u y =>
    have key : diagMap E φ hφA g (q + 1) ∘ₗ wedgeMul A E q (u ⊗ₜ y) =
        wedgeMul A E q (TensorProduct.map (envMap φ).toLinearMap (restrictA φ hφA) (u ⊗ₜ y)) ∘ₗ
          mapLam E φ hφA g q := by
      refine lam_ext fun Y e => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, wedgeMul_tmul_ιMulti, diagMap_tmul,
        mapLam_ιMulti, TensorProduct.map_tmul, Fin.comp_cons]
      rfl
    exact LinearMap.congr_fun key w
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']

/-- `κ` commutes with the diagonal map, for `φ` preserving `𝔮` and `𝔞`. -/
theorem contr_diagMap (hQA : Q.toSubmodule ⊔ A = ⊤) (hφQ : ∀ a ∈ Q, φ a ∈ Q) (q : ℕ)
    (t : KC A E q) :
    contr E R q (diagMap E φ hφA g q t) = diagMap E φ hφA g (q + 1) (contr E R q t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [diagMap_tmul, contr_tmul, contr_tmul, R.S_envMap hQA φ hφQ hφA, R.D_envMap hQA φ hφQ hφA,
      wedgeMul_diagMap]
    rfl
  | add t t' ht ht' => simp only [map_add, ht, ht']

end Equivariance

end Langlands.Archimedean.DolbeaultKoszul
