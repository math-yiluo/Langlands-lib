import Langlands.Stabilization.Ordinary.Local.RegularNormCharacters
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

/-! # A linear coefficient argument for regularity along norms -/

open Filter Topology Polynomial

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v w z

namespace TorusNorm

variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
  [Fintype (E ≃ₐ[K] E)]

private def along (n : (E ≃ₐ[K] E) → ℕ) (a : E) : E[X] :=
  ∏ σ, (1 + X * C (σ a)) ^ n σ

private theorem along_derivative (n : (E ≃ₐ[K] E) → ℕ) (a : E) :
    eval 0 (derivative (along n a)) = ∑ σ, (n σ : E) * σ a := by
  classical
  unfold along
  rw [derivative_prod_finset, eval_finsetSum]
  simp [eval_prod, derivative_pow, derivative_mul]

private theorem along_eval (n : (E ≃ₐ[K] E) → ℕ) (a : E) (t : K)
    (x : Eˣ) (hx : (x : E) = 1 + t • a) :
    eval (algebraMap K E t) (along n a) =
      ((∏ σ : E ≃ₐ[K] E, (Units.map σ.toRingEquiv.toMonoidHom x) ^ n σ : Eˣ) : E) := by
  change _ = Units.coeHom E (∏ σ : E ≃ₐ[K] E, (Units.map σ.toRingEquiv.toMonoidHom x) ^ n σ)
  rw [along, eval_prod, map_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [eval_pow, eval_add, eval_one, eval_mul, eval_X, eval_C, map_pow]
  change _ = (σ (x : E)) ^ n σ
  rw [hx, map_add, map_one, map_smul, Algebra.smul_def]

private theorem clear_powers (n : (E ≃ₐ[K] E) → ℤ) (x : Eˣ) (hx : monomial n x = 1) :
    (∏ σ, (Units.map σ.toRingEquiv.toMonoidHom x) ^ (n σ).toNat) =
      ∏ σ, (Units.map σ.toRingEquiv.toMonoidHom x) ^ (-n σ).toNat := by
  rw [← div_eq_one, ← Finset.prod_div_distrib, ← hx]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, div_eq_mul_inv, ← zpow_sub, Int.toNat_sub_toNat_neg]

variable [TopologicalSpace K] [T1Space K] [NeBot (𝓝[≠] (0 : K))]
  [TopologicalSpace E] [T1Space E] [IsTopologicalRing E] [ContinuousInv₀ E] [ContinuousSMul K E]

private theorem along_eq (n : (E ≃ₐ[K] E) → ℤ) (U : Set Eˣ) (hu : U ∈ 𝓝 1)
    (h : ∀ x ∈ U, monomial n x = 1) (a : E) :
    along (fun σ => (n σ).toNat) a = along (fun σ => (-n σ).toNat) a := by
  have hU : Units.val '' U ∈ 𝓝 (1 : E) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.image_mem_nhds.mpr hu
  have ht : (fun t : K => 1 + t • a) ⁻¹' (Units.val '' U) ∈ 𝓝 0 := by
    apply (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
    simpa using hU
  apply eq_of_infinite_eval_eq
  refine ((infinite_of_mem_nhds _ ht).image (algebraMap K E).injective.injOn).mono ?_
  rintro _ ⟨t, ⟨x, hx, he⟩, rfl⟩
  change eval _ _ = eval _ _
  rw [along_eval _ a t x he, along_eval _ a t x he]
  exact congrArg Units.val (clear_powers n x (h x hx))

private theorem detect [CharZero E] (n : (E ≃ₐ[K] E) → ℤ) (hn : n ≠ 0)
    (U : Set Eˣ) (hu : U ∈ 𝓝 1) : ∃ x ∈ U, monomial n x ≠ 1 := by
  by_contra! h
  have he (a : E) : ∑ σ, (n σ : E) * σ a = 0 := by
    have hh := congrArg (fun p : E[X] => eval 0 (derivative p)) (along_eq n U hu h a)
    rw [along_derivative, along_derivative] at hh
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hh
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) hh
    rw [← sub_mul]
    have hz := congrArg (Int.cast : ℤ → E) (Int.toNat_sub_toNat_neg (n σ))
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hz
    rw [hz]
  have hl := (linearIndependent_algHom_toLinearMap K E E).comp
    (fun σ : E ≃ₐ[K] E => σ.toAlgHom) AlgEquiv.coe_toAlgHom_injective
  have hz : (∑ σ : E ≃ₐ[K] E, (n σ : E) • σ.toAlgHom.toLinearMap) = 0 := by
    ext a
    rw [LinearMap.sum_apply]
    exact he a
  apply hn
  funext σ
  exact_mod_cast (Fintype.linearIndependent_iff.mp hl (fun τ => (n τ : E)) hz σ)

private theorem finite_regular {T : Type w} {ι : Type z} [AddCommGroup T] [TopologicalSpace T]
    [Finite ι] {Z : Type v} [AddCommGroup Z] [TopologicalSpace Z] [T1Space Z]
    (χ : ι → T →+ Z) (hc : ∀ i, Continuous (χ i)) (hd : ∀ i, Dense {t | χ i t ≠ 0}) :
    IsOpen (regular χ) ∧ Dense (regular χ) := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : IsOpen {t | ∀ i ∈ s, χ i t ≠ 0} ∧ Dense {t | ∀ i ∈ s, χ i t ≠ 0} := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      have ho : IsOpen {t | χ i t ≠ 0} := isClosed_singleton.isOpen_compl.preimage (hc i)
      rw [show {t | ∀ j ∈ insert i s, χ j t ≠ 0} =
          {t | χ i t ≠ 0} ∩ {t | ∀ j ∈ s, χ j t ≠ 0} by ext; simp]
      exact ⟨ho.inter ih.1, (hd i).inter_of_isOpen_left ih.2 ho⟩
  simpa [regular] using aux Finset.univ

end TorusNorm

open TorusNorm in
/-- Each kernel has empty interior by testing a curve through zero. -/
theorem regularNormCharacters : RegularNormCharactersStatement.{u,v,w,z} := by
  intro K E _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨detect, ?_⟩
  intro T _ _ _ ι _ χ hc hf
  have hd (i : ι) : Dense {t | χ i t ≠ 0} := by
    obtain ⟨f, n, hcont, hzero, hn, he⟩ := hf i
    refine dense_iff_inter_open.mpr ?_
    rintro U hu ⟨t, ht⟩
    by_cases ht' : χ i t = 0
    · have hnear : (fun x => t + f x) ⁻¹' U ∈ 𝓝 1 :=
        (continuousAt_const.add hcont).preimage_mem_nhds (hu.mem_nhds (by simpa [hzero] using ht))
      obtain ⟨x, hx, hy⟩ := detect n hn _ hnear
      refine ⟨t + f x, hx, ?_⟩
      change χ i (t + f x) ≠ 0
      rw [map_add, ht', zero_add, he]
      exact hy
    · exact ⟨t, ht, ht'⟩
  let : T1Space (Additive Eˣ) := inferInstanceAs (T1Space Eˣ)
  obtain ⟨ho, hdense⟩ := finite_regular χ hc hd
  refine ⟨ho, hdense, ?_⟩
  intro t ht i
  rw [map_neg]
  exact neg_ne_zero.mpr (ht i)

end Langlands.Stabilization.Ordinary.Local
