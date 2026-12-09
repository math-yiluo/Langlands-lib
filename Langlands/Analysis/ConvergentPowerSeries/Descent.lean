import Langlands.Analysis.ConvergentPowerSeries.Noetherian

/-!
# Polynomial ideals in convergent and formal power series

Let `J` be an ideal of complex polynomials in `n` variables. This module compares the ideal `J O`
it generates in the ring `O` of convergent power series with the ideal `J ℂ⟦X⟧` it generates in
the ring of formal power series.

* **Descent** (`mem_map_polynomialToConvergent_of_coe_mem`): a convergent series lying in
  `J ℂ⟦X⟧` lies in `J O`. It agrees with an element of `J O` up to any given order, and Krull's
  intersection theorem in the Noetherian local ring `O` gives the claim.
* **Flatness**: formal power series are flat over polynomials, since they form the adic
  completion of the polynomial ring at the origin. For a flat ring extension, extension of ideals
  commutes with finite intersections and with the colon by an element outside a prime ideal.
  By descent, the same holds for the extension of polynomial ideals to `O`
  (`mem_map_of_mul_mem_map`, `mem_map_inf`).
-/

open MvPowerSeries TensorProduct

namespace Langlands.Analysis.ConvergentPowerSeries

/-! ### Extension of ideals along flat ring maps -/

section Flat

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If `I` kills `n`, then every element of the extended ideal `I S` kills `n` in `S ⊗ N`. -/
theorem tmul_eq_zero_of_mem_map {N : Type*} [AddCommGroup N] [Module R N] {I : Ideal R} {n : N}
    (hn : ∀ a ∈ I, a • n = 0) {x : S} (hx : x ∈ I.map (algebraMap R S)) :
    x ⊗ₜ[R] n = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, hn a ha, TensorProduct.tmul_zero]
  | zero => exact TensorProduct.zero_tmul _ _
  | add y z _ _ hy hz => rw [TensorProduct.add_tmul, hy, hz, add_zero]
  | smul s y _ hy => rw [← TensorProduct.smul_tmul', hy, smul_zero]

variable [Module.Flat R S]

/-- For a flat algebra `S` over `R` and an `R`-linear map `f : R → N`, an element `x` of `S` with
`x ⊗ f 1 = 0` lies in the extension of the ideal `ker f`. -/
theorem mem_map_ker_of_tmul_eq_zero {N : Type*} [AddCommGroup N] [Module R N] (f : R →ₗ[R] N)
    {x : S} (hx : x ⊗ₜ[R] f 1 = 0) : x ∈ Ideal.map (algebraMap R S) (LinearMap.ker f) := by
  have h1 : x ⊗ₜ[R] (1 : R) ∈ LinearMap.ker (AlgebraTensorModule.lTensor S S f) := by
    rw [LinearMap.mem_ker, AlgebraTensorModule.lTensor_tmul]
    exact hx
  rw [Module.Flat.ker_lTensor_eq S S f] at h1
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp h1
  have key : ∀ y : S ⊗[R] LinearMap.ker f,
      TensorProduct.rid R S (AlgebraTensorModule.lTensor S S (LinearMap.ker f).subtype y) ∈
        Ideal.map (algebraMap R S) (LinearMap.ker f) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul s b =>
      rw [AlgebraTensorModule.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ b.2)
    | add y z hy hz =>
      rw [map_add, map_add]
      exact Ideal.add_mem _ hy hz
  have := key y
  rwa [hy, TensorProduct.rid_tmul, one_smul] at this

/-- Extension of ideals along a flat ring map commutes with intersections. -/
theorem map_inf_eq_of_flat (I J : Ideal R) :
    (I ⊓ J).map (algebraMap R S) = I.map (algebraMap R S) ⊓ J.map (algebraMap R S) := by
  refine le_antisymm (Ideal.map_inf_le _) fun x ⟨hxI, hxJ⟩ => ?_
  have hker : LinearMap.ker (I.mkQ.prod J.mkQ) = I ⊓ J := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  rw [← hker]
  refine mem_map_ker_of_tmul_eq_zero _ ?_
  have hsplit : (I.mkQ.prod J.mkQ) (1 : R) =
      ((I.mkQ 1, 0) : (R ⧸ I) × (R ⧸ J)) + ((0, J.mkQ 1) : (R ⧸ I) × (R ⧸ J)) := by
    simp
  rw [hsplit, TensorProduct.tmul_add, tmul_eq_zero_of_mem_map ?_ hxI,
    tmul_eq_zero_of_mem_map ?_ hxJ, add_zero]
  · intro a ha
    rw [Prod.smul_mk, smul_zero, ← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero J).mpr ha]
    rfl
  · intro a ha
    rw [Prod.smul_mk, smul_zero, ← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero I).mpr ha]
    rfl

/-- Along a flat ring map, an element outside a prime ideal `I` is a nonzerodivisor modulo the
extension of `I`. -/
theorem mem_map_of_mul_mem_map_of_flat {I : Ideal R} [hI : I.IsPrime] {r : R} (hr : r ∉ I)
    {x : S} (hx : algebraMap R S r * x ∈ I.map (algebraMap R S)) :
    x ∈ I.map (algebraMap R S) := by
  have hker : LinearMap.ker (I.mkQ ∘ₗ LinearMap.mulLeft R r) = I := by
    ext a
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => (hI.mem_or_mem h).resolve_left hr, fun h => I.mul_mem_left r h⟩
  rw [← hker]
  refine mem_map_ker_of_tmul_eq_zero _ ?_
  have hr1 : (I.mkQ ∘ₗ LinearMap.mulLeft R r) 1 = r • Submodule.Quotient.mk (p := I) 1 := by
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, Submodule.mkQ_apply,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hr1, ← TensorProduct.smul_tmul, Algebra.smul_def]
  refine tmul_eq_zero_of_mem_map (fun a ha => ?_) hx
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact ha

end Flat

/-! ### Formal power series over polynomials -/

section Formal

variable {σ : Type*}

theorem algebraMap_mvPolynomial_apply (p : MvPolynomial σ ℂ) :
    algebraMap (MvPolynomial σ ℂ) (MvPowerSeries σ ℂ) p = (p : MvPowerSeries σ ℂ) := by
  simp [MvPowerSeries.algebraMap_apply', MvPowerSeries.map_id]

/-- Formal power series are flat over polynomials: they form the adic completion of the
polynomial ring at the ideal of the variables. -/
instance flat_mvPowerSeries [Finite σ] :
    Module.Flat (MvPolynomial σ ℂ) (MvPowerSeries σ ℂ) :=
  Module.Flat.of_linearEquiv (toAdicCompletionAlgEquiv σ ℂ).toLinearEquiv

theorem coeff_mul_eq_of_coeff_eq [DecidableEq σ] {k : ℕ} {A A' B B' : MvPowerSeries σ ℂ}
    (hA : ∀ d : σ →₀ ℕ, d.degree < k → coeff d A = coeff d A')
    (hB : ∀ d : σ →₀ ℕ, d.degree < k → coeff d B = coeff d B') :
    ∀ d : σ →₀ ℕ, d.degree < k → coeff d (A * B) = coeff d (A' * B') := by
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h1 : x.1.degree ≤ d.degree := by
    rw [← hx', map_add]
    omega
  have h2 : x.2.degree ≤ d.degree := by
    rw [← hx', map_add]
    omega
  rw [hA _ (lt_of_le_of_lt h1 hd), hB _ (lt_of_le_of_lt h2 hd)]

/-- An element of the extension of a polynomial ideal `J` to formal power series agrees with an
element of `J` up to any given order. -/
theorem exists_mem_coeff_eq_of_mem_map [Finite σ] (J : Ideal (MvPolynomial σ ℂ)) {H : MvPowerSeries σ ℂ}
    (hH : H ∈ J.map (algebraMap (MvPolynomial σ ℂ) (MvPowerSeries σ ℂ))) (k : ℕ) :
    ∃ p ∈ J, ∀ d : σ →₀ ℕ, d.degree < k → coeff d H = coeff d (p : MvPowerSeries σ ℂ) := by
  classical
  induction hH using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p, hp, fun d _ => by rw [algebraMap_mvPolynomial_apply]⟩
  | zero => exact ⟨0, J.zero_mem, fun d _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqy⟩ := hy
    exact ⟨p + q, J.add_mem hp hq, fun d hd => by
      rw [map_add, hpx d hd, hqy d hd, MvPolynomial.coe_add, map_add]⟩
  | smul a x _ hx =>
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨truncTotal k a * p, J.mul_mem_left _ hp, fun d hd => ?_⟩
    rw [smul_eq_mul, MvPolynomial.coe_mul]
    refine coeff_mul_eq_of_coeff_eq (fun e he => ?_) hpx d hd
    rw [MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite, ite_eq_left he]

end Formal

/-! ### Descent to convergent power series -/

section Descent

variable {σ : Type*} [Fintype σ]

theorem coe_mem_map_of_mem_map {J : Ideal (MvPolynomial σ ℂ)}
    {G : convergentSubalgebra σ} (hG : G ∈ J.map (polynomialToConvergent (σ := σ))) :
    (G : MvPowerSeries σ ℂ) ∈
      J.map (algebraMap (MvPolynomial σ ℂ) (MvPowerSeries σ ℂ)) := by
  have hle : J.map (polynomialToConvergent (σ := σ)) ≤
      (J.map (algebraMap (MvPolynomial σ ℂ) (MvPowerSeries σ ℂ))).comap
        (convergentSubalgebra σ).val := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, Ideal.mem_comap]
    have : (convergentSubalgebra σ).val (polynomialToConvergent p) =
        algebraMap (MvPolynomial σ ℂ) (MvPowerSeries σ ℂ) p := by
      simp [algebraMap_mvPolynomial_apply]
    rw [this]
    exact Ideal.mem_map_of_mem _ hp
  exact Ideal.mem_comap.mp (hle hG)

/-- **Descent**: a convergent power series in the ideal generated by a polynomial ideal `J` in
formal power series lies in the ideal generated by `J` in convergent power series. -/
theorem mem_map_polynomialToConvergent_of_coe_mem (J : Ideal (MvPolynomial σ ℂ))
    {G : convergentSubalgebra σ}
    (hG : (G : MvPowerSeries σ ℂ) ∈
      J.map (algebraMap (MvPolynomial σ ℂ) (MvPowerSeries σ ℂ))) :
    G ∈ J.map (polynomialToConvergent (σ := σ)) := by
  classical
  set K : Ideal (convergentSubalgebra σ) := J.map (polynomialToConvergent (σ := σ))
    with hK
  set 𝔪 := IsLocalRing.maximalIdeal (convergentSubalgebra σ) with h𝔪
  have hk : ∀ k : ℕ, ∃ a ∈ K, G - a ∈ 𝔪 ^ k := by
    intro k
    obtain ⟨p, hp, hpG⟩ := exists_mem_coeff_eq_of_mem_map J hG k
    refine ⟨polynomialToConvergent p, Ideal.mem_map_of_mem _ hp, ?_⟩
    apply mem_maximalIdeal_pow_of_coeff_eq_zero
    intro d hd
    simp only [AddSubgroupClass.coe_sub, coe_polynomialToConvergent, map_sub, hpG d hd,
      sub_self]
  have hfin : Module.Finite (convergentSubalgebra σ) (convergentSubalgebra σ ⧸ K) :=
    Module.Finite.of_surjective K.mkQ (Submodule.mkQ_surjective K)
  have hKrull := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := convergentSubalgebra σ)
    (M := convergentSubalgebra σ ⧸ K) 𝔪 (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : (Submodule.Quotient.mk G : convergentSubalgebra σ ⧸ K) ∈
      (⨅ i : ℕ, 𝔪 ^ i • ⊤ :
        Submodule (convergentSubalgebra σ) (convergentSubalgebra σ ⧸ K)) := by
    rw [Submodule.mem_iInf]
    intro k
    obtain ⟨a, ha, hGa⟩ := hk k
    have : (Submodule.Quotient.mk G : convergentSubalgebra σ ⧸ K) =
        (G - a) • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, eq_comm, Submodule.Quotient.eq,
        sub_sub_cancel_left]
      exact K.neg_mem ha
    rw [this]
    exact Submodule.smul_mem_smul hGa Submodule.mem_top
  rw [hKrull, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
  exact hmem

/-- Modulo the extension of a prime polynomial ideal `P` to convergent power series, a polynomial
outside `P` is a nonzerodivisor. -/
theorem mem_map_of_mul_mem_map {P : Ideal (MvPolynomial σ ℂ)} [P.IsPrime]
    {r : MvPolynomial σ ℂ} (hr : r ∉ P) {G : convergentSubalgebra σ}
    (hG : polynomialToConvergent r * G ∈ P.map (polynomialToConvergent (σ := σ))) :
    G ∈ P.map (polynomialToConvergent (σ := σ)) := by
  refine mem_map_polynomialToConvergent_of_coe_mem P
    (mem_map_of_mul_mem_map_of_flat hr ?_)
  have := coe_mem_map_of_mem_map hG
  simpa [algebraMap_mvPolynomial_apply] using this

/-- Extension of polynomial ideals to convergent power series commutes with intersections. -/
theorem mem_map_inf {I J : Ideal (MvPolynomial σ ℂ)} {G : convergentSubalgebra σ}
    (hI : G ∈ I.map (polynomialToConvergent (σ := σ)))
    (hJ : G ∈ J.map (polynomialToConvergent (σ := σ))) :
    G ∈ (I ⊓ J).map (polynomialToConvergent (σ := σ)) := by
  refine mem_map_polynomialToConvergent_of_coe_mem (I ⊓ J) ?_
  rw [map_inf_eq_of_flat]
  exact ⟨coe_mem_map_of_mem_map hI, coe_mem_map_of_mem_map hJ⟩

end Descent

end Langlands.Analysis.ConvergentPowerSeries
