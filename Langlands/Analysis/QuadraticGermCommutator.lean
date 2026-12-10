import Langlands.Analysis.AssociativeCommutatorProduct
import Langlands.Analysis.SmoothComplexGermDerivatives
import Mathlib.Data.List.OfFn

/-!
# Quadratic commutators with multiplication by linear functions

For a weighted sum of constant second derivatives, commuting with
multiplication by a real linear function gives twice the derivative
in its contracted gradient direction.
-/

open Function
open scoped BigOperators Classical ContDiff Nat

namespace Langlands.Analysis

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {σ : Type*} [Fintype σ]

local notation "Operators" x => Module.End ℂ (SmoothComplexGerm x)

namespace SmoothComplexGerm

/-- Constant directional differentiation on smooth germs, linear over the reals
in the direction. -/
def directionalOperator (x : E) : E →ₗ[ℝ] Operators x where
  toFun v := (directionalDerivative x v).toLinearMap
  map_add' v w := by
    apply LinearMap.ext
    intro a
    refine inductionOn a fun f hf => ?_
    change directionalDerivative x (v + w) (ofFun hf) =
      directionalDerivative x v (ofFun hf) + directionalDerivative x w (ofFun hf)
    rw [directionalDerivative_ofFun, directionalDerivative_ofFun, directionalDerivative_ofFun,
      ← ofFun_add]
    exact (ofFun_eq_iff _ _).mpr (Filter.Eventually.of_forall fun y => map_add (fderiv ℝ f y) v w)
  map_smul' c v := by
    apply LinearMap.ext
    intro a
    refine inductionOn a fun f hf => ?_
    have hc : ContDiffAt ℝ ∞ (fun _ : E => (c : ℂ)) x := contDiffAt_const
    change directionalDerivative x (c • v) (ofFun hf) =
      ofFun (hc.mul (contDiffAt_directionalDerivative hf v))
    rw [directionalDerivative_ofFun]
    exact (ofFun_eq_iff _ _).mpr (Filter.Eventually.of_forall fun y =>
      map_smul (fderiv ℝ f y) c v)

/-- The smooth germ of a real covector regarded as complex-valued. -/
def realLinearGerm (x : E) (ℓ : E →L[ℝ] ℝ) : SmoothComplexGerm x :=
  ofFun (Complex.ofRealCLM.contDiff.comp ℓ.contDiff).contDiffAt

private theorem directionalOperator_realLinearGerm (x v : E) (ℓ : E →L[ℝ] ℝ) :
    directionalOperator x v (realLinearGerm x ℓ) =
      algebraMap ℂ (SmoothComplexGerm x) (ℓ v : ℂ) := by
  let L := Complex.ofRealCLM.comp ℓ
  change directionalDerivative x v (ofFun L.contDiff.contDiffAt) = _
  rw [directionalDerivative_ofFun, ← ofFun_const]
  exact (ofFun_eq_iff _ _).mpr (Filter.Eventually.of_forall fun y => by
    change fderiv ℝ L y v = (ℓ v : ℂ)
    rw [L.fderiv]
    rfl)

private theorem directionalOperator_commutator_realLinearGerm
    (x v : E) (ℓ : E →L[ℝ] ℝ) :
    associativeCommutator (R := ℂ) (directionalOperator x v)
      (LinearMap.mulLeft ℂ (realLinearGerm x ℓ)) = (ℓ v : ℂ) • (1 : Operators x) := by
  apply LinearMap.ext
  intro a
  change directionalOperator x v (realLinearGerm x ℓ * a) -
    realLinearGerm x ℓ * directionalOperator x v a = _
  have h := (directionalDerivative x v).leibniz (realLinearGerm x ℓ) a
  change directionalOperator x v (realLinearGerm x ℓ * a) =
    realLinearGerm x ℓ * directionalOperator x v a +
      a * directionalOperator x v (realLinearGerm x ℓ) at h
  rw [h, directionalOperator_realLinearGerm, add_sub_cancel_left, mul_comm, ← Algebra.smul_def]
  rfl

/-- A constant quadratic differential operator on smooth germs. -/
def quadraticOperator (x : E) (v : σ → E) (c : σ → ℝ) : Operators x :=
  ∑ j, (c j : ℂ) • directionalOperator x (v j) ^ 2

/-- The gradient of a real covector contracted against a weighted sum of
squares of constant directions. -/
def quadraticGradient (v : σ → E) (c : σ → ℝ) (ℓ : E →L[ℝ] ℝ) : E :=
  ∑ j, (c j * ℓ (v j)) • v j

theorem quadraticOperator_commutator_realLinearGerm
    (x : E) (v : σ → E) (c : σ → ℝ) (ℓ : E →L[ℝ] ℝ) :
    associativeCommutator (R := ℂ) (quadraticOperator x v c)
      (LinearMap.mulLeft ℂ (realLinearGerm x ℓ)) =
      (2 : ℂ) • directionalOperator x (quadraticGradient v c ℓ) := by
  let M := LinearMap.mulLeft ℂ (realLinearGerm x ℓ)
  have h (e : E) : associativeCommutator (R := ℂ) (directionalOperator x e ^ 2) M =
      (2 * (ℓ e : ℂ)) • directionalOperator x e := by
    let D := directionalOperator x e
    have hD : D * M - M * D = (ℓ e : ℂ) • (1 : Operators x) :=
      directionalOperator_commutator_realLinearGerm x e ℓ
    change D ^ 2 * M - M * D ^ 2 = _
    calc
      _ = D * (D * M - M * D) + (D * M - M * D) * D := by
        simp only [pow_two, mul_sub, sub_mul, mul_assoc]
        abel
      _ = _ := by rw [hD, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, ← add_smul, two_mul]
  rw [associativeCommutator_apply, quadraticOperator, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, quadraticGradient, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  erw [← smul_sub (c j : ℂ)]
  rw [← associativeCommutator_apply (R := ℂ), h, map_smul, smul_smul]
  change ((c j : ℂ) * (2 * (ℓ (v j) : ℂ))) • directionalOperator x (v j) =
    (2 : ℂ) • ((↑(c j * ℓ (v j)) : ℂ) • directionalOperator x (v j))
  rw [smul_smul, Complex.ofReal_mul, mul_left_comm]

private theorem quadraticOperator_commutator_directionalOperator
    (x : E) (v : σ → E) (c : σ → ℝ) (e : E) :
    associativeCommutator (R := ℂ) (quadraticOperator x v c) (directionalOperator x e) = 0 := by
  rw [associativeCommutator_apply, quadraticOperator, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  erw [← smul_sub (c j : ℂ)]
  exact smul_eq_zero_of_right _ (sub_eq_zero.mpr ((commute_directionalDerivative (v j) e).pow_left 2).eq)

/-- For a product of `d` linear multipliers, the `d`-fold commutator is
`2^d d!` times the ordered product of constant derivatives in their
contracted gradient directions. -/
theorem quadraticOperator_commutator_prod_realLinearGerm
    (x : E) (v : σ → E) (c : σ → ℝ) (s : List (E →L[ℝ] ℝ)) :
    let δ := associativeCommutator (R := ℂ) (quadraticOperator x v c)
    (δ ^ s.length) (s.map (fun ℓ => LinearMap.mulLeft ℂ (realLinearGerm x ℓ))).prod =
      ((s.length ! : ℂ) * 2 ^ s.length) •
        (s.map (fun ℓ => directionalOperator x (quadraticGradient v c ℓ))).prod := by
  let δ := associativeCommutator (R := ℂ) (quadraticOperator x v c)
  let M (ℓ : E →L[ℝ] ℝ) := LinearMap.mulLeft ℂ (realLinearGerm x ℓ)
  let D (ℓ : E →L[ℝ] ℝ) := directionalOperator x (quadraticGradient v c ℓ)
  have hM (ℓ : E →L[ℝ] ℝ) : (δ ^ 2) (M ℓ) = 0 := by
    rw [pow_two, Module.End.mul_apply,
      show δ (M ℓ) = (2 : ℂ) • D ℓ from quadraticOperator_commutator_realLinearGerm x v c ℓ,
      map_smul]
    exact smul_eq_zero_of_right _ (quadraticOperator_commutator_directionalOperator x v c _)
  have hp := (associativeCommutator_pow_list_prod (R := ℂ) (quadraticOperator x v c)
    (s.map M) (by
      intro L hL
      obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hL
      exact hM ℓ)).1
  have hD : δ ∘ M = fun ℓ => (2 : ℂ) • D ℓ :=
    funext (quadraticOperator_commutator_realLinearGerm x v c)
  simp only [List.length_map, List.map_map] at hp
  rw [hD] at hp
  have hs : (s.map (fun ℓ => (2 : ℂ) • D ℓ)).prod = (2 : ℂ) ^ s.length • (s.map D).prod := by
    clear hp
    induction s with
    | nil => simp
    | cons ℓ s ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih,
        smul_mul_smul_comm, pow_succ']
  rw [hs, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at hp
  exact hp

/-- Evaluating a product of constant directional derivatives on a smooth germ
is evaluating the iterated Fréchet derivative in those directions. -/
theorem eval_prod_directionalOperator (x : E) {f : E → ℂ}
    (hf : ContDiffAt ℝ ∞ f x) {m : ℕ} (v : Fin m → E) :
    eval x ((List.ofFn fun j => directionalOperator x (v j)).prod (ofFun hf)) =
      iteratedFDeriv ℝ m f x v := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      Module.End.mul_apply]
    change eval x ((List.ofFn fun j => directionalOperator x (Fin.init v j)).prod
      (directionalDerivative x (v (Fin.last m)) (ofFun hf))) = _
    rw [directionalDerivative_ofFun, ih, iteratedFDeriv_succ_apply_right]
    let e := ContinuousLinearMap.apply ℝ ℂ (v (Fin.last m))
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
    have h := e.iteratedFDeriv_comp_left hfd (i := m) (by simp)
    exact congrArg (fun D : E [×m]→L[ℝ] ℂ => D (Fin.init v)) h

end SmoothComplexGerm

end

end Langlands.Analysis
