import Langlands.Stabilization.Local.Archimedean.ArthurOperator
import Langlands.Algebra.HarishChandra.BorelIndependence

/-! # Roots of a split Cartan subalgebra under the twists of a twisted torus

Let `𝔥` be a split Cartan subalgebra of a finite-dimensional complex Lie algebra `𝔤` and `σ` a
Lie algebra automorphism normalizing `𝔥`. Then `σ` maps the root space of `χ` onto that of
`σ χ = χ ∘ σ⁻¹`, every root has a finite orbit, and `σ^{n_χ}` acts on the root space of `χ` by the
scalar `(χ)(σ) = twistRootValue H σ χ` (Mœglin–Waldspurger IX.1.4). For the twists
`σ_X = τ(X) ∘ σ₀` of the points `exp(X) γ₀` of a twisted torus these scalars are
`(χ)(σ_X) = (χ)(σ₀) exp(N_χ(X))`, with `N_χ` the sum of the roots of the orbit of `χ`, and
`(-χ)(σ) = (χ)(σ)⁻¹`. -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra

namespace Langlands.Stabilization.Local.Archimedean.TwistedTorus

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- The weight spaces of a split Cartan subalgebra are independent. -/
theorem iSupIndep_weightSpace (hC : IsSplitCartan H) :
    iSupIndep fun χ : H → ℂ => (weightSpace L χ : Submodule ℂ L) := by
  have : IsLieAbelian H := hC.isLieAbelian
  have h := LieModule.iSupIndep_genWeightSpace ℂ H L
  rw [← LieSubmodule.iSupIndep_toSubmodule] at h
  exact h.mono fun χ => weightSpace_le_genWeightSpace L χ

/-- A nonzero vector lies in at most one weight space. -/
theorem weight_eq_of_mem {χ ψ : H → ℂ} {x : L} (hx : x ∈ weightSpace L χ)
    (hy : x ∈ weightSpace L ψ) (h0 : x ≠ 0) : χ = ψ := by
  funext h
  rw [mem_weightSpace] at hx hy
  exact smul_left_injective ℂ h0 ((hx h).symm.trans (hy h))

/-- A root space is the line through any of its nonzero vectors. -/
theorem exists_smul_eq_of_mem (hC : IsSplitCartan H) {χ : H → ℂ} (hχ0 : χ ≠ 0) {e x : L}
    (he : e ∈ weightSpace L χ) (he0 : e ≠ 0) (hx : x ∈ weightSpace L χ) : ∃ c : ℂ, c • e = x := by
  have hrank := hC.finrank_weightSpace χ hχ0 (weightSpace_ne_bot_of_mem he he0)
  have he0' : (⟨e, he⟩ : weightSpace L χ) ≠ 0 := fun h => he0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ he0').mp hrank ⟨x, hx⟩
  exact ⟨c, congrArg Subtype.val hc⟩

section Twist

variable [FiniteDimensional ℂ L] (σ : L ≃ₗ⁅ℂ⁆ L) (hσ : ∀ h : L, h ∈ H → σ h ∈ H)

/-- The restriction of `σ` to `𝔥`, as a linear map. -/
def cartanTwistMap : H →ₗ[ℂ] H where
  toFun h := ⟨σ h, hσ h h.2⟩
  map_add' x y := Subtype.ext (map_add σ (x : L) (y : L))
  map_smul' c x := Subtype.ext (map_smul σ c (x : L))

theorem cartanTwistMap_bijective : Function.Bijective (cartanTwistMap σ hσ) := by
  have hinj : Function.Injective (cartanTwistMap σ hσ) := fun x y hxy =>
    Subtype.ext (σ.injective (congrArg Subtype.val hxy))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The restriction of `σ` to `𝔥`, as a linear equivalence. -/
def cartanTwist : H ≃ₗ[ℂ] H :=
  LinearEquiv.ofBijective _ (cartanTwistMap_bijective σ hσ)

theorem cartanTwist_apply (h : H) : ((cartanTwist σ hσ h : H) : L) = σ h := rfl

theorem cartanTwist_symm_apply (h : H) : σ ((cartanTwist σ hσ).symm h : L) = h := by
  have := cartanTwist_apply σ hσ ((cartanTwist σ hσ).symm h)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this.symm

/-- The action of `σ` on weights of `𝔥`: `(σ χ)(h) = χ(σ⁻¹ h)`. -/
def twistWeight (χ : H → ℂ) : H → ℂ :=
  χ ∘ (cartanTwist σ hσ).symm

theorem twistWeight_injective : Function.Injective (twistWeight σ hσ) := by
  intro χ ψ h
  funext x
  have := congrFun h (cartanTwist σ hσ x)
  simpa [twistWeight] using this

theorem twistWeight_zero : twistWeight σ hσ 0 = 0 := rfl

theorem twistWeight_neg (χ : H → ℂ) : twistWeight σ hσ (-χ) = -twistWeight σ hσ χ := rfl

theorem iterate_twistWeight_neg (k : ℕ) (χ : H → ℂ) :
    (twistWeight σ hσ)^[k] (-χ) = -(twistWeight σ hσ)^[k] χ := by
  induction k generalizing χ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, twistWeight_neg, ih]

theorem iterate_twistWeight_apply (k : ℕ) (χ : H → ℂ) (h : H) :
    (twistWeight σ hσ)^[k] χ h = χ ((cartanTwist σ hσ).symm^[k] h) := by
  induction k generalizing χ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']
    rfl

/-- `σ` maps the weight space of `χ` into that of `σ χ`. -/
theorem map_mem_weightSpace {χ : H → ℂ} {x : L} (hx : x ∈ weightSpace L χ) :
    σ x ∈ weightSpace L (twistWeight σ hσ χ) := by
  rw [mem_weightSpace] at hx ⊢
  intro h
  have e : ⁅((cartanTwist σ hσ).symm h : L), x⁆ = χ ((cartanTwist σ hσ).symm h) • x :=
    hx ((cartanTwist σ hσ).symm h)
  change ⁅(h : L), σ x⁆ = χ ((cartanTwist σ hσ).symm h) • σ x
  conv_lhs => rw [← cartanTwist_symm_apply σ hσ h]
  rw [← LieEquiv.map_lie, e, map_smul]

theorem pow_mem_weightSpace {χ : H → ℂ} {x : L} (hx : x ∈ weightSpace L χ) (k : ℕ) :
    (σ.toLieHom.toLinearMap ^ k) x ∈ weightSpace L ((twistWeight σ hσ)^[k] χ) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
    exact map_mem_weightSpace σ hσ ih

omit [FiniteDimensional ℂ L] in
theorem pow_injective (k : ℕ) : Function.Injective (σ.toLieHom.toLinearMap ^ k) := by
  rw [Module.End.coe_pow]
  exact σ.injective.iterate k

omit [FiniteDimensional ℂ L] in
/-- The powers of `σ` are Lie algebra maps. -/
theorem pow_lie (k : ℕ) (x y : L) :
    (σ.toLieHom.toLinearMap ^ k) ⁅x, y⁆ =
      ⁅(σ.toLieHom.toLinearMap ^ k) x, (σ.toLieHom.toLinearMap ^ k) y⁆ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, ih]
    exact LieEquiv.map_lie σ _ _

/-- On `𝔥` the powers of `σ` are the powers of its restriction. -/
theorem pow_apply_cartan (k : ℕ) (h : H) :
    (σ.toLieHom.toLinearMap ^ k) (h : L) = (((cartanTwist σ hσ)^[k] h : H) : L) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
    rfl

theorem map_pow_weightSpace_eq_iff {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) (n : ℕ) :
    (weightSpace L χ : Submodule ℂ L).map (σ.toLieHom.toLinearMap ^ n) = weightSpace L χ ↔
      (twistWeight σ hσ)^[n] χ = χ := by
  constructor
  · intro h
    obtain ⟨e, he, he0⟩ := exists_ne_zero_of_weightSpace_ne_bot hχ
    have h1 : (σ.toLieHom.toLinearMap ^ n) e ∈ (weightSpace L χ : Submodule ℂ L) :=
      h ▸ Submodule.mem_map_of_mem he
    exact (weight_eq_of_mem (pow_mem_weightSpace σ hσ he n) h1
      ((map_ne_zero_iff _ (pow_injective σ n)).mpr he0))
  · intro h
    have hle : (weightSpace L χ : Submodule ℂ L).map (σ.toLieHom.toLinearMap ^ n) ≤
        weightSpace L χ := by
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      have := pow_mem_weightSpace σ hσ hx n
      rw [h] at this
      exact this
    exact Submodule.eq_of_le_of_finrank_eq hle
      (Submodule.equivMapOfInjective _ (pow_injective σ n) _).finrank_eq.symm

/-- The images of a root under `σ` are roots. -/
theorem iterate_twistWeight_ne_bot {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) (k : ℕ) :
    weightSpace L ((twistWeight σ hσ)^[k] χ) ≠ ⊥ := by
  obtain ⟨e, he, he0⟩ := exists_ne_zero_of_weightSpace_ne_bot hχ
  exact weightSpace_ne_bot_of_mem (pow_mem_weightSpace σ hσ he k)
    ((map_ne_zero_iff _ (pow_injective σ k)).mpr he0)

theorem iterate_twistWeight_ne_zero {χ : H → ℂ} (hχ0 : χ ≠ 0) (k : ℕ) :
    (twistWeight σ hσ)^[k] χ ≠ 0 := by
  intro h
  apply hχ0
  apply (twistWeight_injective σ hσ).iterate k
  rw [h]
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, twistWeight_zero]

theorem twistWeight_mem_cartanRoots {χ : H → ℂ} (hχ : χ ∈ cartanRoots H) :
    twistWeight σ hσ χ ∈ cartanRoots H :=
  ⟨iterate_twistWeight_ne_zero σ hσ hχ.1 1, iterate_twistWeight_ne_bot σ hσ hχ.2 1⟩

variable (hC : IsSplitCartan H)
include hσ hC

omit hσ in
/-- The roots form a finite set. -/
theorem cartanRoots_finite : (cartanRoots H).Finite := by
  obtain ⟨W⟩ := hC.nonempty_weightBasis
  apply (Set.finite_range fun i => ⇑(W.w i)).subset
  intro ψ hψ
  obtain ⟨i, hi⟩ := W.exists_index hψ.2
  exact ⟨i, hi⟩

theorem exists_iterate_twistWeight_eq {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) :
    ∃ n, 0 < n ∧ (twistWeight σ hσ)^[n] χ = χ := by
  obtain ⟨W⟩ := hC.nonempty_weightBasis
  have hfin : {ψ : H → ℂ | weightSpace L ψ ≠ ⊥}.Finite := by
    apply (Set.finite_range fun i => ⇑(W.w i)).subset
    intro ψ hψ
    obtain ⟨i, hi⟩ := W.exists_index hψ
    exact ⟨i, hi⟩
  have hmem : ∀ k, (twistWeight σ hσ)^[k] χ ∈ {ψ : H → ℂ | weightSpace L ψ ≠ ⊥} := fun k =>
    iterate_twistWeight_ne_bot σ hσ hχ k
  obtain ⟨m, n, hmn, hEq⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  refine ⟨n - m, Nat.sub_pos_of_lt hmn, ?_⟩
  apply (twistWeight_injective σ hσ).iterate m
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn.le]
  exact hEq.symm

/-- `n_χ` is the least `n ≥ 1` with `σⁿ χ = χ`. -/
theorem twistOrbitLength_spec {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) :
    0 < twistOrbitLength H σ.toLieHom.toLinearMap χ ∧
      (twistWeight σ hσ)^[twistOrbitLength H σ.toLieHom.toLinearMap χ] χ = χ ∧
      ∀ k, 0 < k → k < twistOrbitLength H σ.toLieHom.toLinearMap χ →
        (twistWeight σ hσ)^[k] χ ≠ χ := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (weightSpace L χ : Submodule ℂ L).map
      (σ.toLieHom.toLinearMap ^ n) = weightSpace L χ := by
    obtain ⟨n, hn, h⟩ := exists_iterate_twistWeight_eq σ hσ hC hχ
    exact ⟨n, hn, (map_pow_weightSpace_eq_iff σ hσ hχ n).mpr h⟩
  unfold twistOrbitLength
  simp only [hex, ↓reduceDIte]
  refine ⟨(Nat.find_spec hex).1,
    (map_pow_weightSpace_eq_iff σ hσ hχ _).mp (Nat.find_spec hex).2, ?_⟩
  intro k hk hlt heq
  exact Nat.find_min hex hlt ⟨hk, (map_pow_weightSpace_eq_iff σ hσ hχ k).mpr heq⟩

/-- The orbit length is determined by the action on weights. -/
theorem twistOrbitLength_eq_of_spec {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) {n : ℕ}
    (hn : 0 < n) (hfix : (twistWeight σ hσ)^[n] χ = χ)
    (hmin : ∀ k, 0 < k → k < n → (twistWeight σ hσ)^[k] χ ≠ χ) :
    twistOrbitLength H σ.toLieHom.toLinearMap χ = n := by
  obtain ⟨h1, h2, h3⟩ := twistOrbitLength_spec σ hσ hC hχ
  rcases lt_trichotomy (twistOrbitLength H σ.toLieHom.toLinearMap χ) n with hlt | heq | hgt
  · exact absurd h2 (hmin _ h1 hlt)
  · exact heq
  · exact absurd hfix (h3 n hn hgt)

/-- The weights `σᵏ χ`, `0 ≤ k < n_χ`, are distinct. -/
theorem iterate_twistWeight_ne {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) {k l : ℕ} (hkl : k < l)
    (hl : l < twistOrbitLength H σ.toLieHom.toLinearMap χ) :
    (twistWeight σ hσ)^[k] χ ≠ (twistWeight σ hσ)^[l] χ := by
  intro h
  apply (twistOrbitLength_spec σ hσ hC hχ).2.2 (l - k) (Nat.sub_pos_of_lt hkl) (by omega)
  apply (twistWeight_injective σ hσ).iterate k
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkl.le]
  exact h.symm

/-- `σ^{n_χ}` acts on the root space of `χ` by the scalar `(χ)(σ)`. -/
theorem twistRootValue_spec {χ : H → ℂ} (hχ0 : χ ≠ 0) (hχ : weightSpace L χ ≠ ⊥) {x : L}
    (hx : x ∈ weightSpace L χ) :
    (σ.toLieHom.toLinearMap ^ twistOrbitLength H σ.toLieHom.toLinearMap χ) x =
      twistRootValue H σ.toLieHom.toLinearMap χ • x := by
  classical
  obtain ⟨e, he, he0⟩ := exists_ne_zero_of_weightSpace_ne_bot hχ
  have hσn : (σ.toLieHom.toLinearMap ^ twistOrbitLength H σ.toLieHom.toLinearMap χ) e ∈
      weightSpace L χ := by
    have := pow_mem_weightSpace σ hσ he (twistOrbitLength H σ.toLieHom.toLinearMap χ)
    rwa [(twistOrbitLength_spec σ hσ hC hχ).2.1] at this
  obtain ⟨c, hc⟩ := exists_smul_eq_of_mem hC hχ0 he he0 hσn
  have hex : ∃ c : ℂ, ∀ x ∈ weightSpace L χ,
      (σ.toLieHom.toLinearMap ^ twistOrbitLength H σ.toLieHom.toLinearMap χ) x = c • x := by
    refine ⟨c, fun y hy => ?_⟩
    obtain ⟨β, rfl⟩ := exists_smul_eq_of_mem hC hχ0 he he0 hy
    rw [map_smul, ← hc, smul_comm]
  unfold twistRootValue
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec x hx

/-- The scalar `(χ)(σ)` of a root is nonzero. -/
theorem twistRootValue_ne_zero {χ : H → ℂ} (hχ0 : χ ≠ 0) (hχ : weightSpace L χ ≠ ⊥) :
    twistRootValue H σ.toLieHom.toLinearMap χ ≠ 0 := by
  obtain ⟨e, he, he0⟩ := exists_ne_zero_of_weightSpace_ne_bot hχ
  intro h0
  have := twistRootValue_spec σ hσ hC hχ0 hχ he
  rw [h0, zero_smul] at this
  exact he0 (pow_injective σ _ (this.trans (map_zero _).symm))

/-- `χ` and `-χ` have the same orbit length. -/
theorem twistOrbitLength_neg {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥)
    (hχ' : weightSpace L (-χ) ≠ ⊥) :
    twistOrbitLength H σ.toLieHom.toLinearMap (-χ) =
      twistOrbitLength H σ.toLieHom.toLinearMap χ := by
  obtain ⟨h1, h2, h3⟩ := twistOrbitLength_spec σ hσ hC hχ
  refine twistOrbitLength_eq_of_spec σ hσ hC hχ' h1 ?_ ?_
  · rw [iterate_twistWeight_neg, h2]
  · intro k hk hlt heq
    rw [iterate_twistWeight_neg, neg_inj] at heq
    exact h3 k hk hlt heq

/-- `(-χ)(σ) = (χ)(σ)⁻¹`, from an `𝔰𝔩₂`-triple of `χ`. -/
theorem twistRootValue_neg_mul {χ : H → ℂ} (hχ0 : χ ≠ 0) (hχ : weightSpace L χ ≠ ⊥) :
    twistRootValue H σ.toLieHom.toLinearMap (-χ) * twistRootValue H σ.toLieHom.toLinearMap χ =
      1 := by
  obtain ⟨e, he, f, hf, h, hef, hval⟩ := hC.exists_sl2 χ hχ0 hχ
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [show χ 0 = 0 from (weightForm hχ).map_zero] at hval
    exact two_ne_zero hval.symm
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [lie_zero] at hef
    exact hh0 (Subtype.ext hef.symm)
  have hχ' : weightSpace L (-χ) ≠ ⊥ := weightSpace_ne_bot_of_mem hf hf0
  have hneg0 : -χ ≠ 0 := neg_ne_zero.mpr hχ0
  set n := twistOrbitLength H σ.toLieHom.toLinearMap χ with hn
  have hlen := twistOrbitLength_neg σ hσ hC hχ hχ'
  have he' := twistRootValue_spec σ hσ hC hχ0 hχ he
  have hf' := twistRootValue_spec σ hσ hC hneg0 hχ' hf
  rw [hlen] at hf'
  set c := twistRootValue H σ.toLieHom.toLinearMap χ
  set c' := twistRootValue H σ.toLieHom.toLinearMap (-χ)
  have hbr : (σ.toLieHom.toLinearMap ^ n) (h : L) = (c' * c) • (h : L) := by
    rw [← hef, pow_lie, he', hf', smul_lie, lie_smul, smul_smul, mul_comm c c']
  rw [pow_apply_cartan σ hσ] at hbr
  have hH : (cartanTwist σ hσ)^[n] h = (c' * c) • h := Subtype.ext hbr
  have hfix := (twistOrbitLength_spec σ hσ hC hχ).2.1
  have hinv : (cartanTwist σ hσ).symm^[n] ((cartanTwist σ hσ)^[n] h) = h := by
    have hk : ∀ (k : ℕ) (y : H),
        (cartanTwist σ hσ).symm^[k] ((cartanTwist σ hσ)^[k] y) = y := by
      intro k
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply' (⇑(cartanTwist σ hσ)) k y,
          Function.iterate_succ_apply (⇑(cartanTwist σ hσ).symm) k,
          LinearEquiv.symm_apply_apply, ih]
    exact hk n h
  have key : χ h = χ ((c' * c) • h) := by
    conv_lhs => rw [← hinv, ← iterate_twistWeight_apply σ hσ n χ, hfix]
    rw [hH]
  rw [show χ ((c' * c) • h) = (c' * c) * χ h from (weightForm hχ).map_smul (c' * c) h, hval]
    at key
  have : (c' * c) * 2 = 1 * 2 := by rw [← key, one_mul]
  exact mul_right_cancel₀ two_ne_zero this

end Twist

section Torus

variable [FiniteDimensional ℂ L] (σ₀ : L ≃ₗ⁅ℂ⁆ L) (hσ₀ : ∀ h : L, h ∈ H → σ₀ h ∈ H)
  (τ : H → L ≃ₗ⁅ℂ⁆ L) (hτ : ∀ X : H, IsWeightExponential H X (τ X)) (hC : IsSplitCartan H)

include hτ hC in
omit [FiniteDimensional ℂ L] in
/-- `τ(X)` fixes `𝔥` pointwise. -/
theorem torus_apply_cartan (X : H) {h : L} (hh : h ∈ H) : τ X h = h := by
  have h0 : h ∈ weightSpace L (0 : H → ℂ) := by
    rw [← LieSubmodule.mem_toSubmodule, hC.weightSpace_zero]
    exact hh
  rw [hτ X 0 h h0, Pi.zero_apply, Complex.exp_zero, one_smul]

include hσ₀ hτ hC in
omit [FiniteDimensional ℂ L] in
/-- `σ_X = τ(X) ∘ σ₀` normalizes `𝔥`. -/
theorem twist_mem (X : H) : ∀ h : L, h ∈ H → (σ₀.trans (τ X)) h ∈ H := fun h hh => by
  rw [LieEquiv.trans_apply, torus_apply_cartan τ hτ hC X (hσ₀ h hh)]
  exact hσ₀ h hh

include hτ hC in
/-- `σ_X` and `σ₀` agree on `𝔥`. -/
theorem cartanTwist_torus (X : H) :
    cartanTwist (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) = cartanTwist σ₀ hσ₀ := by
  ext h
  rw [cartanTwist_apply, cartanTwist_apply, LieEquiv.trans_apply,
    torus_apply_cartan τ hτ hC X (hσ₀ h h.2)]

include hτ hC in
theorem twistWeight_torus (X : H) :
    twistWeight (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) = twistWeight σ₀ hσ₀ := by
  funext χ
  unfold twistWeight
  rw [cartanTwist_torus σ₀ hσ₀ τ hτ hC X]

include hτ in
/-- `σ_Xᵏ x = exp(∑_{1 ≤ i ≤ k} (σ₀ⁱ χ)(X)) σ₀ᵏ x` on the weight space of `χ`. -/
theorem torusTwist_pow_apply (X : H) {χ : H → ℂ} {x : L} (hx : x ∈ weightSpace L χ) (k : ℕ) :
    ((σ₀.trans (τ X)).toLieHom.toLinearMap ^ k) x =
      Complex.exp (∑ i ∈ Finset.range k, (twistWeight σ₀ hσ₀)^[i + 1] χ X) •
        (σ₀.toLieHom.toLinearMap ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : σ₀ ((σ₀.toLieHom.toLinearMap ^ k) x) ∈
        weightSpace L ((twistWeight σ₀ hσ₀)^[k + 1] χ) := by
      have := pow_mem_weightSpace σ₀ hσ₀ hx (k + 1)
      rwa [pow_succ', Module.End.mul_apply] at this
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, pow_succ' σ₀.toLieHom.toLinearMap,
      Module.End.mul_apply]
    change Complex.exp _ • τ X (σ₀ ((σ₀.toLieHom.toLinearMap ^ k) x)) = _
    rw [hτ X _ _ hmem, smul_smul, ← Complex.exp_add, Finset.sum_range_succ]
    rfl

include hσ₀ hτ hC in
/-- The orbit length of a root does not depend on the point of the torus. -/
theorem twistOrbitLength_torus (X : H) {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) :
    twistOrbitLength H (torusTwist σ₀ τ X) χ = twistOrbitLength H σ₀.toLieHom.toLinearMap χ := by
  obtain ⟨h1, h2, h3⟩ := twistOrbitLength_spec σ₀ hσ₀ hC hχ
  have hw := twistWeight_torus σ₀ hσ₀ τ hτ hC X
  refine twistOrbitLength_eq_of_spec (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) hC hχ h1 ?_ ?_
  · rw [hw]
    exact h2
  · rw [hw]
    exact h3

/-- `N_χ(X) = ∑_{1 ≤ i ≤ n_χ} (σ₀ⁱ χ)(X)`, the sum of the roots of the orbit of `χ`. -/
def orbitSum (χ : H → ℂ) (X : H) : ℂ :=
  ∑ i ∈ Finset.range (twistOrbitLength H σ₀.toLieHom.toLinearMap χ),
    (twistWeight σ₀ hσ₀)^[i + 1] χ X

/-- The sum of the roots of the orbit of a root, as a linear form. -/
def orbitForm {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) : H →ₗ[ℂ] ℂ :=
  ∑ i ∈ Finset.range (twistOrbitLength H σ₀.toLieHom.toLinearMap χ),
    weightForm (iterate_twistWeight_ne_bot σ₀ hσ₀ hχ (i + 1))

theorem coe_orbitForm {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) :
    ⇑(orbitForm σ₀ hσ₀ hχ) = orbitSum σ₀ hσ₀ χ := by
  funext X
  simp only [orbitForm, orbitSum, LinearMap.sum_apply, weightForm_apply]

include hτ hC in
/-- `(χ)(σ_X) = (χ)(σ₀) exp(N_χ(X))`. -/
theorem twistRootValue_torus (X : H) {χ : H → ℂ} (hχ0 : χ ≠ 0) (hχ : weightSpace L χ ≠ ⊥) :
    twistRootValue H (torusTwist σ₀ τ X) χ =
      twistRootValue H σ₀.toLieHom.toLinearMap χ * Complex.exp (orbitSum σ₀ hσ₀ χ X) := by
  obtain ⟨e, he, he0⟩ := exists_ne_zero_of_weightSpace_ne_bot hχ
  have hX := twistRootValue_spec (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) hC hχ0 hχ he
  have h0 := twistRootValue_spec σ₀ hσ₀ hC hχ0 hχ he
  change (torusTwist σ₀ τ X ^ twistOrbitLength H (torusTwist σ₀ τ X) χ) e =
    twistRootValue H (torusTwist σ₀ τ X) χ • e at hX
  rw [twistOrbitLength_torus σ₀ hσ₀ τ hτ hC X hχ] at hX
  have hp := torusTwist_pow_apply σ₀ hσ₀ τ hτ X he
    (twistOrbitLength H σ₀.toLieHom.toLinearMap χ)
  change (torusTwist σ₀ τ X ^ _) e = _ at hp
  rw [hp, h0, smul_smul] at hX
  refine smul_left_injective ℂ he0 ?_
  change twistRootValue H (torusTwist σ₀ τ X) χ • e = _
  rw [← hX, mul_comm]
  rfl

include hσ₀ hτ hC in
/-- `(-χ)(σ_X) (χ)(σ_X) = 1`. -/
theorem twistRootValue_torus_neg_mul (X : H) {χ : H → ℂ} (hχ0 : χ ≠ 0)
    (hχ : weightSpace L χ ≠ ⊥) :
    twistRootValue H (torusTwist σ₀ τ X) (-χ) * twistRootValue H (torusTwist σ₀ τ X) χ = 1 :=
  twistRootValue_neg_mul (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) hC hχ0 hχ

end Torus

end Langlands.Stabilization.Local.Archimedean.TwistedTorus
