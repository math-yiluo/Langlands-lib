import Langlands.AlgebraicGeometry.AffineLinearFlat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.RingHom.Flat

/-! # Proof that surjective affine-linear maps of affine spaces are flat -/

universe u

open AlgebraicGeometry MvPolynomial

namespace Langlands.AlgebraicGeometry.AffineLinearFlat

variable {K : Type u} [Field K] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The linear polynomial `Σ_i f(e_i) x_i` of a linear functional `f` on `K^ι`. -/
noncomputable def lin (f : Module.Dual K (ι → K)) : MvPolynomial ι K :=
  ∑ i, C (f (Pi.single i 1)) * X i

lemma lin_add (f g : Module.Dual K (ι → K)) : lin (f + g) = lin f + lin g := by
  simp [lin, add_mul, Finset.sum_add_distrib]

lemma lin_smul (a : K) (f : Module.Dual K (ι → K)) : lin (a • f) = C a * lin f := by
  simp [lin, Finset.mul_sum, mul_assoc]

lemma lin_sum {τ : Type u} (s : Finset τ) (f : τ → Module.Dual K (ι → K)) :
    lin (∑ t ∈ s, f t) = ∑ t ∈ s, lin (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lin]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lin_add, ih]

lemma lin_proj (i : ι) : lin (LinearMap.proj i : Module.Dual K (ι → K)) = X i := by
  simp [lin, Pi.single_apply]

variable {τ : Type u} [Fintype τ] [DecidableEq τ]
  (b : Module.Basis τ K (Module.Dual K (ι → K))) (c' : τ → K)

/-- The vectors of `K^ι` dual to the basis `b` of the dual space. -/
noncomputable def dualVec (s : τ) : ι → K :=
  (Module.evalEquiv K (ι → K)).symm (b.dualBasis s)

omit [DecidableEq ι] in
lemma apply_dualVec (s t : τ) : b t (dualVec b s) = if t = s then 1 else 0 := by
  have h : Module.evalEquiv K (ι → K) (dualVec b s) = b.dualBasis s := by
    simp [dualVec]
  have := congrArg (fun φ => φ (b t)) h
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply] at this
  rw [this, Module.Basis.dualBasis_apply_self]

omit [DecidableEq ι] in
lemma sum_dualVec (v : ι → K) : ∑ s, b s v • dualVec b s = v := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K _).mp fun f => ?_
  have hf : ∀ t, b t (∑ s, b s v • dualVec b s - v) = 0 := by
    intro t
    simp [map_sum, apply_dualVec]
  have : (Module.Dual.eval K (ι → K) (∑ s, b s v • dualVec b s - v)) = 0 :=
    b.ext fun t => by simpa using hf t
  simpa using congrArg (fun φ => φ f) this

/-- The affine change of coordinates `y_s ↦ c' s + lin (b s)`. -/
noncomputable def toFun : MvPolynomial τ K →ₐ[K] MvPolynomial ι K :=
  aeval fun s => C (c' s) + lin (b s)

/-- Its inverse `x_i ↦ Σ_s (dualVec s)_i (y_s - c' s)`. -/
noncomputable def invFun : MvPolynomial ι K →ₐ[K] MvPolynomial τ K :=
  aeval fun i => ∑ s, C (dualVec b s i) * (X s - C (c' s))

lemma invFun_lin (f : Module.Dual K (ι → K)) :
    invFun b c' (lin f) = ∑ t, C (f (dualVec b t)) * (X t - C (c' t)) := by
  have hf (t : τ) : f (dualVec b t) = ∑ i, dualVec b t i * f (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ (dualVec b t)]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [lin, map_sum, map_mul, invFun, aeval_X, algHom_C, algebraMap_eq, hf, map_sum,
    Finset.sum_mul, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma toFun_invFun : (toFun b c').comp (invFun b c') = AlgHom.id K _ := by
  refine MvPolynomial.algHom_ext fun i => ?_
  have h₁ : ∑ s, dualVec b s i • b s = (LinearMap.proj i : Module.Dual K (ι → K)) := by
    refine LinearMap.ext fun v => ?_
    have := congrFun (sum_dualVec b v) i
    simpa [Finset.sum_apply, mul_comm] using this
  simp only [AlgHom.comp_apply, invFun, aeval_X, map_sum, map_mul, map_sub, toFun, algHom_C,
    algebraMap_eq, AlgHom.id_apply, add_sub_cancel_left]
  rw [← lin_proj (K := K) i, ← h₁, lin_sum]
  simp [lin_smul]

lemma invFun_toFun : (invFun b c').comp (toFun b c') = AlgHom.id K _ := by
  refine MvPolynomial.algHom_ext fun s => ?_
  simp only [AlgHom.comp_apply, toFun, aeval_X, map_add, invFun_lin, algHom_C, algebraMap_eq,
    apply_dualVec, AlgHom.id_apply]
  simp

lemma bijective_toFun : Function.Bijective (toFun b c') := by
  have hl : Function.LeftInverse (invFun b c') (toFun b c') := fun p =>
    congrArg (fun φ : MvPolynomial τ K →ₐ[K] MvPolynomial τ K => φ p) (invFun_toFun b c')
  have hr : Function.RightInverse (invFun b c') (toFun b c') := fun p =>
    congrArg (fun φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K => φ p) (toFun_invFun b c')
  exact ⟨hl.injective, hr.surjective⟩

omit [Fintype ι] [DecidableEq ι] in
lemma flat_rename_inr (σ κ : Type u) :
    (rename (R := K) (Sum.inr : κ → σ ⊕ κ)).toRingHom.Flat := by
  have h := sumAlgEquiv_comp_rename_inr K σ κ
  have e : (rename (R := K) (Sum.inr : κ → σ ⊕ κ)).toRingHom =
      (sumAlgEquiv K σ κ).symm.toRingHom.comp (algebraMap (MvPolynomial κ K)
        (MvPolynomial σ (MvPolynomial κ K))) := by
    refine RingHom.ext fun p => ?_
    have := congrArg (fun φ => (sumAlgEquiv K σ κ).symm (φ p)) h
    simpa using this
  rw [e]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (RingHom.Flat.of_bijective (sumAlgEquiv K σ κ).symm.bijective)

theorem flat : FlatStatement.{u} := by
  intro K _ ι κ _ _ A hA c
  classical
  -- the rows of `A`
  let ℓ : κ → Module.Dual K (ι → K) := fun j => (LinearMap.proj j).comp A
  have hℓ : LinearIndependent K ℓ := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    obtain ⟨v, hv⟩ := hA (Pi.single j 1)
    have := congrArg (fun φ : Module.Dual K (ι → K) => φ v) hg
    simpa [ℓ, LinearMap.sum_apply, hv, Pi.single_apply, hj] using this
  let σ := Module.Basis.sumExtendIndex hℓ
  let b : Module.Basis (σ ⊕ κ) K (Module.Dual K (ι → K)) :=
    (Module.Basis.sumExtend hℓ).reindex (Equiv.sumComm κ σ)
  have hb (j : κ) : b (Sum.inr j) = ℓ j := by
    simp [b, Module.Basis.sumExtend, Module.Basis.coe_extend]
    rfl
  have : Module.Finite K (Module.Dual K (ι → K)) := inferInstance
  have : Finite (σ ⊕ κ) := Module.Finite.finite_basis b
  let : Fintype (σ ⊕ κ) := Fintype.ofFinite _
  let c' : σ ⊕ κ → K := Sum.elim (fun _ => 0) c
  have hcomp : (comorphism K A c).toRingHom =
      (toFun b c').toRingHom.comp (rename (R := K) (Sum.inr : κ → σ ⊕ κ)).toRingHom := by
    have : comorphism K A c = (toFun b c').comp (rename Sum.inr) := by
      refine MvPolynomial.algHom_ext fun j => ?_
      simp [comorphism, toFun, hb, ℓ, lin, c']
    rw [this]
    rfl
  rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom, hcomp]
  exact RingHom.Flat.comp (flat_rename_inr σ κ) (RingHom.Flat.of_bijective (bijective_toFun b c'))

end Langlands.AlgebraicGeometry.AffineLinearFlat
