import Langlands.BaseChange.ScalarExtensionNorm
import Langlands.ClassFieldTheory.Local.LocalFieldOrder

/-! # Norms of norm-one elements of a quadratic factor from a cyclic scalar extension

Let `F` be a characteristic-zero nonarchimedean local field, `K/F` a finite field extension with
an involution `τ`, and `E/F` an abelian extension with `E → K` not landing in the fixed field
`K⁺` of `τ`. Assume that the norms from `E` are the elements of even valuation, and let `A` be
a cyclic `F`-algebra from which every unit of `F` is a norm. Every `γ ∈ Kˣ` with
`γ · τ(γ) = 1` is then the norm from `K ⊗_F A` of some `u` with `u · (τ ⊗ 1)(u) = 1`. -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.BaseChange

universe u v w

open ClassFieldTheory.Local ClassFieldTheory.Local.Artin

/-- **Hilbert's Theorem 90 for an involution**, by an explicit formula: if `γ · τ(γ) = 1`, then
`γ = y / τ(y)` with `y = 1 + γ`, or `y = e - τ(e)` when `γ = -1`. -/
theorem exists_div_of_mul_involution_eq_one {K : Type*} [Field K] (τ : K ≃+* K)
    (hτ : ∀ x, τ (τ x) = x) {e : K} (he : τ e ≠ e) {γ : K} (hγ : γ * τ γ = 1) :
    ∃ y : K, y ≠ 0 ∧ γ = y / τ y := by
  by_cases h : γ = -1
  · have hy : τ e - e ≠ 0 := sub_ne_zero.2 he
    refine ⟨e - τ e, sub_ne_zero.2 (Ne.symm he), ?_⟩
    rw [map_sub, hτ, h]
    have : e - τ e = -(τ e - e) := by ring
    rw [this, neg_div, div_self hy]
  · have hγ0 : γ ≠ 0 := by
      rintro rfl
      simp at hγ
    have h1 : 1 + γ ≠ 0 := fun h' => h (by linear_combination h')
    have hτγ : τ γ = γ⁻¹ := eq_inv_of_mul_eq_one_right hγ
    refine ⟨1 + γ, h1, ?_⟩
    rw [map_add, map_one, hτγ]
    have h2 : 1 + γ⁻¹ = (1 + γ) / γ := by field_simp; ring
    rw [h2, div_div_eq_mul_div, mul_div_assoc, mul_div_left_comm, div_self h1, mul_one]

section Core

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- **Norm-one elements of a quadratic factor are norms of norm-one elements.** -/
theorem exists_unitary_norm_eq_core
    (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K]
    (τ : K ≃ₐ[F] K) (hτ : ∀ x, τ (τ x) = x)
    {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    (ι : E →ₐ[F] K) (e₀ : E) (he₀ : τ (ι e₀) ≠ ι e₀)
    (v : Additive Fˣ →+ ℤ)
    (hE : ∀ x : Fˣ, x ∈ (Units.map (Algebra.norm F : E →* F)).range ↔ Even (v (Additive.ofMul x)))
    {A : Type w} [CommRing A] [Algebra F A] {σ : A ≃ₐ[F] A} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l)
    (hA : ∀ x : Fˣ, v (Additive.ofMul x) = 0 →
      x ∈ (Units.map (Algebra.norm F : A →* F)).range)
    (γ : Kˣ) (hγ : (γ : K) * τ γ = 1) :
    ∃ u : (K ⊗[F] A)ˣ,
      (u : K ⊗[F] A) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : A ≃ₐ[F] A) u = 1 ∧
        Algebra.norm K (u : K ⊗[F] A) = γ := by
  -- the fixed field of `τ`
  let H : Subgroup (K ≃ₐ[F] K) := Subgroup.zpowers τ
  let Kp : IntermediateField F K := IntermediateField.fixedField H
  have mem_Kp : ∀ x : K, x ∈ Kp ↔ τ x = x := by
    intro x
    rw [IntermediateField.mem_fixedField_iff]
    constructor
    · intro h
      exact h τ (Subgroup.mem_zpowers τ)
    · intro h g hg
      change g ∈ Subgroup.zpowers τ at hg
      rw [Subgroup.zpowers_eq_closure] at hg
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        rw [Set.mem_singleton_iff.1 hg]
        exact h
      | one => rfl
      | mul g g' _ _ hg hg' => rw [AlgEquiv.mul_apply, hg', hg]
      | inv g _ hg =>
        calc g⁻¹ x = g⁻¹ (g x) := by rw [hg]
          _ = x := by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
  have hτne : τ ≠ 1 := by
    intro h
    exact he₀ (by rw [h]; rfl)
  have hτ2 : τ ^ 2 = 1 := by
    ext x
    rw [pow_two, AlgEquiv.mul_apply, hτ]
    rfl
  have hfin : Module.finrank Kp K = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
    exact orderOf_eq_prime hτ2 hτne
  let : Algebra.IsQuadraticExtension Kp K := ⟨hfin⟩
  let : IsAbelianGalois Kp K :=
    { toIsGalois := inferInstance
      toIsMulCommutative := inferInstance }
  -- the involution as an element of `Gal(K/K⁺)`
  let τp : K ≃ₐ[Kp] K :=
    { τ.toRingEquiv with
      commutes' := fun x => (mem_Kp (x : K)).1 x.2 }
  have hτp : τp ≠ 1 := by
    intro h
    apply he₀
    exact DFunLike.congr_fun h (ι e₀)
  -- the scalar extension `K⁺ ⊗ E → K` is onto
  let q : Kp ⊗[F] E →ₐ[Kp] K :=
    Algebra.TensorProduct.lift (Algebra.ofId Kp K) ι (fun _ _ => Commute.all _ _)
  have hq : Function.Surjective q := by
    have hsimple := Subalgebra.isSimpleOrder_of_finrank (F := Kp) (E := K) hfin
    rcases hsimple.eq_bot_or_eq_top q.range with hb | ht
    · exfalso
      have hmem : ι e₀ ∈ q.range := ⟨1 ⊗ₜ e₀, by simp [q]⟩
      rw [hb, Algebra.mem_bot] at hmem
      obtain ⟨c, hc⟩ := hmem
      apply he₀
      rw [← hc]
      exact (mem_Kp _).1 c.2
    · intro y
      have : y ∈ q.range := by rw [ht]; trivial
      exact this
  -- local field structure on `K⁺`
  let := LocalField.FiniteExtension.normedField F Kp
  let := LocalField.FiniteExtension.valuativeRel F Kp
  let := LocalField.FiniteExtension.isLocalField F Kp
  let := ClassFieldTheory.Local.Artin.spectral_hasExtension F Kp
  have hcmp : ∀ x : Kpˣ, x ∈ (Units.map (Algebra.norm Kp : K →* Kp)).range ↔
      Units.map (Algebra.norm F : Kp →* F) x ∈ (Units.map (Algebra.norm F : E →* F)).range :=
    fun x => norm_mem_iff_of_tensorField q hq x
  -- some norm from `K⁺` has odd valuation
  have hodd : ∃ x₀ : Kpˣ,
      ¬ Even (v (Additive.ofMul (Units.map (Algebra.norm F : Kp →* F) x₀))) := by
    by_contra hall
    push Not at hall
    apply hτp
    obtain ⟨a, ha⟩ := arithmeticFiniteArtin_surjective Kp K τp
    rw [← ha]
    rw [arithmeticFiniteArtin_eq_one_iff]
    exact (hcmp a).2 ((hE _).2 (hall a))
  obtain ⟨x₀, hx₀⟩ := hodd
  obtain ⟨t, ht⟩ := Int.not_even_iff_odd.1 hx₀
  -- Hilbert 90
  have he' : τ.toRingEquiv (ι e₀) ≠ ι e₀ := he₀
  obtain ⟨y, hy0, hy⟩ := exists_div_of_mul_involution_eq_one τ.toRingEquiv hτ he' hγ
  let z : Kˣ := Units.mk0 y hy0
  let nz : Kpˣ := Units.map (Algebra.norm Kp : K →* Kp) z
  let N : Kpˣ →* Fˣ := Units.map (Algebra.norm F : Kp →* F)
  let w : Kpˣ → ℤ := fun x => v (Additive.ofMul (N x))
  have hv_mul : ∀ a b : Kpˣ, w (a * b) = w a + w b := by
    intro a b
    simp only [w, map_mul, ofMul_mul, map_add]
  have hv_zpow : ∀ (a : Kpˣ) (m : ℤ), w (a ^ m) = m * w a := by
    intro a m
    simp only [w, map_zpow, ofMul_zpow, map_zsmul, smul_eq_mul]
  have ha : Even (w nz) := (hE _).1 ((hcmp nz).1 ⟨z, rfl⟩)
  obtain ⟨r, hr⟩ := ha
  let k : Kpˣ := x₀ ^ (-r) * nz ^ t
  have hk : w (nz * k * k) = 0 := by
    simp only [k, hv_mul, hv_zpow]
    have ht' : w x₀ = 2 * t + 1 := ht
    rw [ht', hr]
    ring
  -- `z k` is a norm from `K ⊗ A`
  let kK : Kˣ := Units.map (algebraMap Kp K).toMonoidHom k
  have hnorm_zk : Algebra.norm F ((z * kK : Kˣ) : K) = (N (nz * k * k) : F) := by
    change Algebra.norm F ((z : K) * algebraMap Kp K k) = Algebra.norm F
      (Algebra.norm Kp (z : K) * (k : Kp) * (k : Kp))
    rw [← Algebra.norm_norm (S := Kp) (a := (z : K) * algebraMap Kp K k), map_mul,
      Algebra.norm_algebraMap, hfin, pow_two, mul_assoc]
  have hzk : Units.map (Algebra.norm F : K →* F) (z * kK) ∈
      (Units.map (Algebra.norm F : A →* F)).range := by
    have hunit : Units.map (Algebra.norm F : K →* F) (z * kK) = N (nz * k * k) :=
      Units.ext hnorm_zk
    rw [hunit]
    exact hA _ hk
  obtain ⟨w, hw⟩ := (norm_mem_iff_scalarExtension K hσ (z * kK)).2 hzk
  have hw' : Algebra.norm K (w : K ⊗[F] A) = (z : K) * algebraMap Kp K k :=
    congrArg Units.val hw
  -- the twisted quotient
  let T : K ⊗[F] A ≃ₐ[F] K ⊗[F] A :=
    Algebra.TensorProduct.congr τ (AlgEquiv.refl : A ≃ₐ[F] A)
  have hTT : ∀ x, T (T x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [T, hτ]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hTnorm : ∀ x, Algebra.norm K (T x) = τ (Algebra.norm K x) := by
    intro x
    have he : RingHom.comp (algebraMap K (K ⊗[F] A)) (τ.toRingEquiv : K →+* K) =
        RingHom.comp (T.toRingEquiv : K ⊗[F] A →+* K ⊗[F] A) (algebraMap K (K ⊗[F] A)) := by
      ext c
      simp [T, Algebra.TensorProduct.algebraMap_apply]
    have h := Algebra.norm_eq_of_equiv_equiv τ.toRingEquiv T.toRingEquiv he x
    rw [h]
    exact (τ.toRingEquiv.apply_symm_apply _).symm
  let Tw : (K ⊗[F] A)ˣ := Units.map T.toMonoidHom w
  refine ⟨w * Tw⁻¹, ?_, ?_⟩
  · have hTu : T ((w * Tw⁻¹ : (K ⊗[F] A)ˣ) : K ⊗[F] A) = (Tw * w⁻¹ : (K ⊗[F] A)ˣ) := by
      have h1 : T ((Tw⁻¹ : (K ⊗[F] A)ˣ) : K ⊗[F] A) = ((w⁻¹ : (K ⊗[F] A)ˣ) : K ⊗[F] A) := by
        have h2 : (w : K ⊗[F] A) * T ((Tw⁻¹ : (K ⊗[F] A)ˣ) : K ⊗[F] A) = 1 := by
          have h3 : (w : K ⊗[F] A) = T (Tw : K ⊗[F] A) := (hTT _).symm
          rw [h3, ← map_mul, Units.mul_inv, map_one]
        exact (Units.eq_inv_of_mul_eq_one_left h2)
      rw [Units.val_mul, map_mul, h1, Units.val_mul]
      rfl
    rw [hTu, ← Units.val_mul]
    simp
  · rw [Units.val_mul, map_mul]
    have hinv : Algebra.norm K ((Tw⁻¹ : (K ⊗[F] A)ˣ) : K ⊗[F] A) =
        (Algebra.norm K (Tw : K ⊗[F] A))⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    rw [hinv]
    change Algebra.norm K (w : K ⊗[F] A) * (Algebra.norm K (T (w : K ⊗[F] A)))⁻¹ = γ
    rw [hTnorm, hw', map_mul]
    have hτk : τ (algebraMap Kp K k) = algebraMap Kp K k := (mem_Kp _).1 (k : Kp).2
    rw [hτk, hy]
    have hk0 : algebraMap Kp K k ≠ 0 := by
      rw [ne_eq, map_eq_zero]
      exact k.ne_zero
    have hτy : τ y ≠ 0 := by
      rw [ne_eq, map_eq_zero]
      exact hy0
    change y * _ * (τ y * _)⁻¹ = y / τ y
    field_simp

/-- **Norm-one elements of a quadratic factor are norms of norm-one elements**, for a field
`K` in any universe: `K` is transported to the universe of `F` along a primitive element. -/
theorem exists_unitary_norm_eq
    (K : Type*) [Field K] [Algebra F K] [FiniteDimensional F K]
    (τ : K ≃ₐ[F] K) (hτ : ∀ x, τ (τ x) = x)
    {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    (ι : E →ₐ[F] K) (e₀ : E) (he₀ : τ (ι e₀) ≠ ι e₀)
    (v : Additive Fˣ →+ ℤ)
    (hE : ∀ x : Fˣ, x ∈ (Units.map (Algebra.norm F : E →* F)).range ↔ Even (v (Additive.ofMul x)))
    {A : Type w} [CommRing A] [Algebra F A] {σ : A ≃ₐ[F] A} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l)
    (hA : ∀ x : Fˣ, v (Additive.ofMul x) = 0 →
      x ∈ (Units.map (Algebra.norm F : A →* F)).range)
    (γ : Kˣ) (hγ : (γ : K) * τ γ = 1) :
    ∃ u : (K ⊗[F] A)ˣ,
      (u : K ⊗[F] A) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : A ≃ₐ[F] A) u = 1 ∧
        Algebra.norm K (u : K ⊗[F] A) = γ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  have hint : IsIntegral F α := IsIntegral.of_finite F α
  have : Fact (Irreducible (minpoly F α)) := ⟨minpoly.irreducible hint⟩
  let e : AdjoinRoot (minpoly F α) ≃ₐ[F] K :=
    (IntermediateField.adjoinRootEquivAdjoin F hint).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have : FiniteDimensional F (AdjoinRoot (minpoly F α)) :=
    LinearEquiv.finiteDimensional e.symm.toLinearEquiv
  let τ' : AdjoinRoot (minpoly F α) ≃ₐ[F] AdjoinRoot (minpoly F α) := (e.trans τ).trans e.symm
  have hτ' : ∀ x, τ' (τ' x) = x := by
    intro x
    simp [τ', hτ]
  let ι' : E →ₐ[F] AdjoinRoot (minpoly F α) := (e.symm : K →ₐ[F] _).comp ι
  have he₀' : τ' (ι' e₀) ≠ ι' e₀ := by
    intro h
    apply he₀
    have h' := congrArg e h
    simpa [τ', ι'] using h'
  let γ' : (AdjoinRoot (minpoly F α))ˣ := Units.map (e.symm : K →ₐ[F] _).toMonoidHom γ
  have hγ' : (γ' : AdjoinRoot (minpoly F α)) * τ' γ' = 1 := by
    apply e.injective
    simpa [γ', τ'] using hγ
  obtain ⟨u', hu1, hu2⟩ := exists_unitary_norm_eq_core _ τ' hτ' ι' e₀ he₀' v hE hσ hA γ' hγ'
  let Φ : AdjoinRoot (minpoly F α) ⊗[F] A ≃ₐ[F] K ⊗[F] A :=
    Algebra.TensorProduct.congr e AlgEquiv.refl
  refine ⟨Units.map Φ.toMonoidHom u', ?_, ?_⟩
  · have hcomm : ∀ x, Algebra.TensorProduct.congr τ (AlgEquiv.refl : A ≃ₐ[F] A) (Φ x) =
        Φ (Algebra.TensorProduct.congr τ' (AlgEquiv.refl : A ≃ₐ[F] A) x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b => simp [Φ, τ']
      | add x y hx hy => simp only [map_add, hx, hy]
    change Φ (u' : _) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : A ≃ₐ[F] A) (Φ u') = 1
    rw [hcomm, ← map_mul, hu1, map_one]
  · have he : (algebraMap K (K ⊗[F] A)).comp (e.toRingEquiv : AdjoinRoot (minpoly F α) →+* K) =
        (Φ.toRingEquiv : _ →+* _).comp (algebraMap _ (AdjoinRoot (minpoly F α) ⊗[F] A)) := by
      refine RingHom.ext fun c => ?_
      simp [Φ, Algebra.TensorProduct.algebraMap_apply]
    have h := Algebra.norm_eq_of_equiv_equiv e.toRingEquiv Φ.toRingEquiv he (u' : _)
    have h2 : e (Algebra.norm _ (u' : AdjoinRoot (minpoly F α) ⊗[F] A)) =
        Algebra.norm K (Φ (u' : _)) := by
      rw [h]
      exact e.toRingEquiv.apply_symm_apply _
    change Algebra.norm K (Φ (u' : _)) = γ
    rw [← h2, hu2]
    simp [γ']

end Core

end Langlands.BaseChange
