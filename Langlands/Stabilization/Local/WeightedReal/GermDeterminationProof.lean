import Langlands.Stabilization.Local.WeightedReal.GermDetermination
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Detection of distribution coefficients and the constant germ case -/

noncomputable section

open Classical Langlands.GMFamily TensorProduct Filter
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

section Contraction

variable (U : Type*) [AddCommGroup U] [Module ℂ U]
  {D : Type*} [AddCommGroup D] [Module ℂ D]

private def contract (φ : D →ₗ[ℂ] ℂ) : U ⊗[ℂ] D →ₗ[ℂ] U :=
  (TensorProduct.rid ℂ U).toLinearMap.comp (φ.lTensor U)

private theorem contract_tmul (φ : D →ₗ[ℂ] ℂ) (u : U) (d : D) :
    contract U φ (u ⊗ₜ[ℂ] d) = φ d • u := rfl

variable {U}

private theorem contract_natural {W : Type*} [AddCommGroup W] [Module ℂ W]
    (q : U →ₗ[ℂ] W) (φ : D →ₗ[ℂ] ℂ) (z : U ⊗[ℂ] D) :
    contract W φ (q.rTensor D z) = q (contract U φ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u d => rw [LinearMap.rTensor_tmul, contract_tmul, contract_tmul, map_smul]
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem contract_coord {ι : Type*} (b : Module.Basis ι ℂ U)
    (φ : D →ₗ[ℂ] ℂ) (z : U ⊗[ℂ] D) (i : ι) :
    b.repr (contract U φ z) i = φ (equivFinsuppOfBasisLeft b z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul u d =>
    rw [contract_tmul, map_smul, Finsupp.smul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]

private theorem detect {F : Type*} (φ : F → D →ₗ[ℂ] ℂ)
    (hφ : ∀ x y : D, (∀ f, φ f x = φ f y) → x = y) (z w : U ⊗[ℂ] D) :
    z = w ↔ ∀ f, contract U (φ f) z = contract U (φ f) w := by
  refine ⟨fun h _ => congrArg _ h, fun h => ?_⟩
  let b := Module.Free.chooseBasis ℂ U
  apply (equivFinsuppOfBasisLeft b).injective
  apply Finsupp.ext
  intro i
  apply hφ
  intro f
  rw [← contract_coord, ← contract_coord, h]

end Contraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)

private theorem contract_eval {D : Type*} [AddCommGroup D] [Module ℂ D] (φ : D →ₗ[ℂ] ℂ)
    (z : logFunctions R a ⊗[ℂ] D) (H : regular R a) :
    (contract (logFunctions R a) φ z).val H = φ (evalLift R a D H z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u d =>
    rw [contract_tmul]
    change φ d * u.val H = φ (u.val H • d)
    rw [map_smul, smul_eq_mul, mul_comm]
  | add z w hz hw =>
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hz hw

private theorem scalar_test {D : Type*} [AddCommGroup D] [Module ℂ D] (φ : D →ₗ[ℂ] ℂ)
    (z w : logFunctions R a ⊗[ℂ] D) :
    contract (GermSpace R a) φ (toTensorGerm R a D z) =
      contract (GermSpace R a) φ (toTensorGerm R a D w) ↔
    WeaklyEquivalent R a (fun H => φ (evalLift R a D H z))
      (fun H => φ (evalLift R a D H w)) := by
  rw [toTensorGerm, contract_natural, contract_natural, ← sub_eq_zero, ← map_sub,
    ← LinearMap.mem_ker, Submodule.ker_mkQ]
  change WeaklyZero R a (fun H => (contract _ φ z).val H - (contract _ φ w).val H) ↔ _
  simp only [contract_eval]
  rfl

private theorem no_forms (h : ∀ α ∈ R, restrictedRoot a α = 0) :
    projectedForms R a = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro β hb
  obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hb
  obtain ⟨b, _, hβ⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hu
  apply hn
  rw [h α hα, map_zero]
  rfl

private theorem constant_eval (h : projectedForms R a = ∅) (v : logFunctions R a)
    (x y : regular R a) : v.val x = v.val y := by
  apply Algebra.adjoin_induction (p := fun f _ => f x = f y) _ _ _ _ v.property
  · rintro _ ⟨α, _, _⟩
    exact False.elim (by simpa [h] using α.property)
  · intro r
    rfl
  · intro f g _ _ hf hg
    exact congrArg₂ (· + ·) hf hg
  · intro f g _ _ hf hg
    exact congrArg₂ (· * ·) hf hg

private theorem vanishes_at_zero (h : projectedForms R a = ∅)
    (x : regular R a) (hx : x.val = 0) (v : logFunctions R a)
    (hv : v ∈ weakKernel R a) : v.val x = 0 := by
  obtain ⟨r, hr, hu⟩ := hv
  have hx' : x.val ∈ cone R a 1 := by simp [cone, h]
  have hp : pure x ≤ approach R a 1 := by
    rw [approach, ← map_le_iff_le_comap, map_pure, hx]
    exact pure_le_nhdsWithin (hx ▸ hx')
  obtain ⟨C, hC⟩ := (hu 1 one_pos).bound
  have hb : ‖v.val x‖ ≤ C * ‖‖x.val‖ ^ r‖ := hp hC
  simpa [hx, Real.zero_rpow hr.ne'] using hb

private theorem trivial_germs (h : projectedForms R a = ∅)
    (D : Type*) [AddCommGroup D] [Module ℂ D] :
    ∃ e : GermSpace R a ⊗[ℂ] D ≃ₗ[ℂ] D,
      (∀ (z : logFunctions R a ⊗[ℂ] D) (H : regular R a),
        e (toTensorGerm R a D z) = evalLift R a D H z) ∧
      ∀ d : D, e.symm d = toTensorGerm R a D (1 ⊗ₜ[ℂ] d) := by
  let x : regular R a := ⟨0, by simp [regular, h]⟩
  let ev : logFunctions R a →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp (logFunctions R a).toSubmodule.subtype
  let g := (weakKernel R a).liftQ ev (fun v hv => vanishes_at_zero R a h x rfl v hv)
  let T := (TensorProduct.lid ℂ D).toLinearMap.comp (g.rTensor D)
  let S := (toTensorGerm R a D).comp (TensorProduct.mk ℂ (logFunctions R a) D 1)
  have ht (v : logFunctions R a) (d : D) :
      T (toTensorGerm R a D (v ⊗ₜ[ℂ] d)) = v.val x • d := rfl
  have hst (z : GermSpace R a ⊗[ℂ] D) : S (T z) = z := by
    obtain ⟨w, rfl⟩ := LinearMap.rTensor_surjective D (weakKernel R a).mkQ_surjective z
    change S (T (toTensorGerm R a D w)) = _
    induction w using TensorProduct.inductionOn with
    | tmul v d =>
      rw [ht]
      have he : v.val x • (1 : logFunctions R a) = v := by
        apply Subtype.ext
        funext H
        change v.val x * 1 = v.val H
        exact (mul_one _).trans (constant_eval R a h v x H)
      change toTensorGerm R a D ((1 : logFunctions R a) ⊗ₜ[ℂ] (v.val x • d)) =
        toTensorGerm R a D (v ⊗ₜ[ℂ] d)
      rw [← smul_tmul, he]
    | add z w hz hw => simp only [map_add, hz, hw]
  have hts (d : D) : T (S d) = d := (ht 1 d).trans (one_smul ℂ d)
  refine ⟨LinearEquiv.ofLinearMap T S (LinearMap.ext hts) (LinearMap.ext hst), ?_, fun _ => rfl⟩
  intro z H
  change T (toTensorGerm R a D z) = _
  induction z using TensorProduct.inductionOn with
  | tmul v d =>
    rw [ht, constant_eval R a h v x H]
    rfl
  | add z w hz hw => simp only [map_add, hz, hw]

theorem germDetermination : GermDeterminationStatement R a := by
  constructor
  · intro X _ _ _ F _ _ π hπ D z w
    let φ (f : F) : D →ₗ[ℂ] ℂ :=
      { toFun := fun d => d.val (π f)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have sep (u v : D) (h : ∀ f, φ f u = φ f v) : u = v := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro x
      obtain ⟨f, rfl⟩ := hπ x
      exact h f
    refine (detect (D := ↥D) (U := GermSpace R a) (F := F) φ sep
      (toTensorGerm R a D z) (toTensorGerm R a D w)).trans ?_
    apply forall_congr'
    intro f
    have hφ (d : D) : φ f d = d.val (π f) := rfl
    have hs := scalar_test R a (D := ↥D) (φ f) z w
    simp only [hφ] at hs
    exact hs
  · intro h
    have h0 := no_forms R a h
    exact ⟨h0, trivial_germs R a h0⟩

end Langlands.Stabilization.Local.WeightedReal.LogGerms
