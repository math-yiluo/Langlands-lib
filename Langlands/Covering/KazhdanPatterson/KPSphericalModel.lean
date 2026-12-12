import Langlands.Covering.KazhdanPatterson.CoverCartanLattice
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Representation.Whittaker.Iwasawa
import Langlands.Group.GL.TorusConjugateIntegralGeneration

/-! # An abstract model of a cover of `GL_{m+1}` with a spherical vector -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa Langlands.Conductor
  Langlands.GeneralLinear.TorusConjugateIntegral

universe uF uΓ uE uC

variable {F : Type uF} [Field F] {Γ₀ : Type uΓ} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation F Γ₀) (m : ℕ)

/-- A group `E` over `GL_{m+1}(F)` with a central homomorphism `ζ : C → E`, a character `χ` of
`C`, a splitting `κ` over the integral subgroup, a splitting `nU` over the upper unipotent
subgroup, and a lift `t` of the lattice `ϖ^{n ℤ^{m+1}}` of diagonal matrices. -/
structure CoverSphericalModel (E : Type uE) [Group E] (C : Type uC) [Group C] where
  n : ℕ
  n_ne_zero : n ≠ 0
  ϖ : Fˣ
  hϖ : IsUniformizingElement v ϖ
  proj : E →* GeneralLinear (m + 1) F
  ζ : C →* E
  ζ_comm : ∀ c e, ζ c * e = e * ζ c
  proj_ζ : ∀ c, ∃ a : Fˣ, proj (ζ c) = GeneralLinear.scalar a
  ker_proj : ∀ e, proj e = 1 → ∃ c, ζ c = e
  χ : C →* ℂˣ
  κ : integralSubgroup v.integer m →* E
  proj_κ : ∀ k, proj (κ k) = k
  χ_eq_one : ∀ c k, ζ c = κ k → χ c = 1
  nU : upperUnipotent (m + 1) F →* E
  proj_nU : ∀ u, proj (nU u) = u
  conj_nU : ∀ (e : E) (u : upperUnipotent (m + 1) F)
    (h : proj e * u.val * (proj e)⁻¹ ∈ upperUnipotent (m + 1) F), e * nU u * e⁻¹ = nU ⟨_, h⟩
  nU_eq_κ : ∀ (u : upperUnipotent (m + 1) F) (k : integralSubgroup v.integer m),
    (u : GeneralLinear (m + 1) F) = k → nU u = κ k
  nL : lowerUnipotent (m + 1) F →* E
  proj_nL : ∀ y, proj (nL y) = y
  conj_nL : ∀ (e : E) (y : lowerUnipotent (m + 1) F)
    (h : proj e * y.val * (proj e)⁻¹ ∈ lowerUnipotent (m + 1) F), e * nL y * e⁻¹ = nL ⟨_, h⟩
  nL_eq_κ : ∀ (y : lowerUnipotent (m + 1) F) (k : integralSubgroup v.integer m),
    (y : GeneralLinear (m + 1) F) = k → nL y = κ k
  t : Multiplicative (Fin (m + 1) → ℤ) →* E
  proj_t : ∀ b, proj (t b) = torus ϖ (n • Multiplicative.toAdd b)
  tC : C
  ζ_tC : ζ tC = t (Multiplicative.ofAdd 1)
  t_comm_κ : ∀ b (d : Fin (m + 1) → Fˣ) (hd : diagonalUnits d ∈ integralSubgroup v.integer m),
    t b * κ ⟨_, hd⟩ = κ ⟨_, hd⟩ * t b
  perm_conj_t : ∀ (w : Equiv.Perm (Fin (m + 1)))
    (hw : GeneralLinear.permutation (m + 1) F w ∈ integralSubgroup v.integer m) b,
    (κ ⟨_, hw⟩)⁻¹ * t b * κ ⟨_, hw⟩ = t (Multiplicative.ofAdd (Multiplicative.toAdd b ∘ w))
  dichotomy : ∀ (e : E) (lam : Fin (m + 1) → ℤ), proj e = torus ϖ lam →
    (∃ (d : Fin (m + 1) → Fˣ) (hd : diagonalUnits d ∈ integralSubgroup v.integer m) (c : C),
      κ ⟨_, hd⟩ * e * (κ ⟨_, hd⟩)⁻¹ = ζ c * e ∧ χ c ≠ 1) ∨
    ∃ b c k, e = t b * ζ c * κ k

namespace CoverSphericalModel

variable {v m} {E : Type uE} [Group E] {C : Type uC} [Group C] (M : CoverSphericalModel v m E C)

/-! ### Matrix facts -/

omit [LinearOrderedCommGroupWithZero Γ₀] in
theorem diagonalUnits_conj_mem_upperUnipotent (d : Fin (m + 1) → Fˣ)
    {u : GeneralLinear (m + 1) F} (hu : u ∈ upperUnipotent (m + 1) F) :
    diagonalUnits d * u * (diagonalUnits d)⁻¹ ∈ upperUnipotent (m + 1) F := by
  rw [← map_inv]
  refine ⟨?_, fun i => ?_⟩
  · intro i j hij
    change (diagonalUnits d * u * diagonalUnits d⁻¹) i j = 0
    rw [diagonalUnits_mul_mul_apply, hu.1 hij, mul_zero, zero_mul]
  · change (diagonalUnits d * u * diagonalUnits d⁻¹) i i = 1
    rw [diagonalUnits_mul_mul_apply, hu.2 i, mul_one, Pi.inv_apply, Units.val_inv_eq_inv_val,
      mul_inv_cancel₀ (d i).ne_zero]

omit [LinearOrderedCommGroupWithZero Γ₀] in
theorem torus_conj_mem_upperUnipotent (ϖ : Fˣ) (lam : Fin (m + 1) → ℤ)
    {u : GeneralLinear (m + 1) F} (hu : u ∈ upperUnipotent (m + 1) F) :
    torus ϖ lam * u * (torus ϖ lam)⁻¹ ∈ upperUnipotent (m + 1) F :=
  diagonalUnits_conj_mem_upperUnipotent _ hu

/-- An upper unipotent matrix which is a scalar multiple of an integral matrix is integral. -/
theorem mem_integral_of_unipotent_eq_scalar_mul {y k : GeneralLinear (m + 1) F} {a : Fˣ}
    (hy : y ∈ upperUnipotent (m + 1) F) (hk : k ∈ integralSubgroup v.integer m)
    (h : y = GeneralLinear.scalar a * k) : y ∈ integralSubgroup v.integer m := by
  have hk' := (mem_integralSubgroup v.integer m k).1 hk
  have h1 : k = diagonalUnits (fun _ => a⁻¹) * y * diagonalUnits 1 := by
    rw [map_one, mul_one, diagonalUnits_const_eq_scalar, h, ← mul_assoc, ← map_mul,
      inv_mul_cancel, map_one, one_mul]
  have h2 : k⁻¹ = diagonalUnits 1 * y⁻¹ * diagonalUnits (fun _ => a) := by
    rw [map_one, one_mul, diagonalUnits_const_eq_scalar, h, mul_inv_rev, mul_assoc, ← map_inv,
      ← map_mul, inv_mul_cancel, map_one, mul_one]
  have ha1 : v ((a⁻¹ : Fˣ) : F) ≤ 1 := by
    have := hk'.1 0 0
    rw [h1, diagonalUnits_mul_mul_apply, hy.2 0] at this
    simp only [Pi.one_apply, Units.val_one, mul_one] at this
    exact (Valuation.mem_integer_iff v _).1 this
  have ha2 : v (a : F) ≤ 1 := by
    have := hk'.2 0 0
    rw [h2, diagonalUnits_mul_mul_apply, (inv_mem hy).2 0] at this
    simp only [Pi.one_apply, Units.val_one, one_mul] at this
    exact (Valuation.mem_integer_iff v _).1 this
  have ha : v (a : F) = 1 := by
    refine le_antisymm ha2 ?_
    rw [Units.val_inv_eq_inv_val, map_inv₀] at ha1
    have hpos : 0 < v (a : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 a.ne_zero)
    exact (inv_le_one₀ hpos).1 ha1
  rw [h, ← diagonalUnits_const_eq_scalar]
  exact mul_mem (diagonalUnits_mem v _ fun _ => ha) hk

/-! ### Basic consequences of the axioms -/

theorem t_one_eq : M.t (Multiplicative.ofAdd 1) = M.ζ M.tC := M.ζ_tC.symm

theorem χ_eq_one_of_mem {c : C} (h : M.ζ c ∈ M.κ.range) : M.χ c = 1 := by
  obtain ⟨k, hk⟩ := h
  exact M.χ_eq_one c k hk.symm

/-- Conjugation of `nU` by a lift of a diagonal lattice element. -/
theorem t_conj_nU (b : Multiplicative (Fin (m + 1) → ℤ)) (u : upperUnipotent (m + 1) F) :
    ∃ u' : upperUnipotent (m + 1) F, M.t b * M.nU u * (M.t b)⁻¹ = M.nU u' ∧
      (u' : GeneralLinear (m + 1) F) =
        torus M.ϖ (M.n • Multiplicative.toAdd b) * u * (torus M.ϖ (M.n • Multiplicative.toAdd b))⁻¹ := by
  have h := torus_conj_mem_upperUnipotent M.ϖ (M.n • Multiplicative.toAdd b) u.2
  rw [← M.proj_t] at h
  refine ⟨_, M.conj_nU _ u h, ?_⟩
  change M.proj (M.t b) * u.val * (M.proj (M.t b))⁻¹ = _
  rw [M.proj_t]


/-- Conjugation of `nU` by an element lying over a diagonal matrix. -/
theorem conj_nU_diag (e : E) (d : Fin (m + 1) → Fˣ) (he : M.proj e = diagonalUnits d)
    (u : upperUnipotent (m + 1) F) :
    ∃ u' : upperUnipotent (m + 1) F, e * M.nU u * e⁻¹ = M.nU u' ∧
      (u' : GeneralLinear (m + 1) F) = diagonalUnits d * u * (diagonalUnits d)⁻¹ := by
  have h := diagonalUnits_conj_mem_upperUnipotent d u.2
  rw [← he] at h
  refine ⟨_, M.conj_nU _ u h, ?_⟩
  change M.proj e * u.val * (M.proj e)⁻¹ = _
  rw [he]

theorem proj_t_eq_diagonalUnits (b : Multiplicative (Fin (m + 1) → ℤ)) :
    M.proj (M.t b) = diagonalUnits fun i => M.ϖ ^ (M.n • Multiplicative.toAdd b) i :=
  M.proj_t b

theorem proj_t_inv_eq_diagonalUnits (b : Multiplicative (Fin (m + 1) → ℤ)) :
    M.proj (M.t b)⁻¹ = diagonalUnits fun i => (M.ϖ ^ (M.n • Multiplicative.toAdd b) i)⁻¹ := by
  rw [map_inv, M.proj_t, torus_inv]

/-- A scalar is a power of the uniformizer times a scalar unit. -/
theorem scalar_eq_torus_mul (a : Fˣ) :
    ∃ j : ℤ, ∃ u : Fˣ, v (u : F) = 1 ∧
      GeneralLinear.scalar a = torus M.ϖ (fun _ => j) * diagonalUnits (fun _ : Fin (m + 1) => u) := by
  obtain ⟨j, hj⟩ := M.hϖ.2 a a.ne_zero
  have hpos : v (M.ϖ : F) ≠ 0 := (Valuation.ne_zero_iff v).2 M.ϖ.ne_zero
  refine ⟨j, M.ϖ ^ (-j) * a, ?_, ?_⟩
  · rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hj, ← zpow_add₀ hpos,
      neg_add_cancel, zpow_zero]
  · rw [← diagonalUnits_const_eq_scalar, torus, ← map_mul]
    congr 1
    funext i
    simp

omit [LinearOrderedCommGroupWithZero Γ₀] in
theorem diagonalUnits_conj_mem_lowerUnipotent (d : Fin (m + 1) → Fˣ)
    {y : GeneralLinear (m + 1) F} (hy : y ∈ lowerUnipotent (m + 1) F) :
    diagonalUnits d * y * (diagonalUnits d)⁻¹ ∈ lowerUnipotent (m + 1) F := by
  rw [mem_lowerUnipotent_iff] at hy
  rw [← map_inv, mem_lowerUnipotent_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [diagonalUnits_mul_mul_apply, hy.1 i j hij, mul_zero, zero_mul]
  · rw [diagonalUnits_mul_mul_apply, hy.2 i, mul_one, Pi.inv_apply, Units.val_inv_eq_inv_val,
      mul_inv_cancel₀ (d i).ne_zero]

omit [LinearOrderedCommGroupWithZero Γ₀] in
theorem torus_inv_conj_mem_upperUnipotent (ϖ : Fˣ) (lam : Fin (m + 1) → ℤ)
    {u : GeneralLinear (m + 1) F} (hu : u ∈ upperUnipotent (m + 1) F) :
    (torus ϖ lam)⁻¹ * u * torus ϖ lam ∈ upperUnipotent (m + 1) F := by
  have := diagonalUnits_conj_mem_upperUnipotent (fun i => (ϖ ^ lam i)⁻¹) hu
  rwa [← torus_inv, inv_inv] at this

omit [LinearOrderedCommGroupWithZero Γ₀] in
theorem torus_inv_conj_mem_lowerUnipotent (ϖ : Fˣ) (lam : Fin (m + 1) → ℤ)
    {y : GeneralLinear (m + 1) F} (hy : y ∈ lowerUnipotent (m + 1) F) :
    (torus ϖ lam)⁻¹ * y * torus ϖ lam ∈ lowerUnipotent (m + 1) F := by
  have := diagonalUnits_conj_mem_lowerUnipotent (fun i => (ϖ ^ lam i)⁻¹) hy
  rwa [← torus_inv, inv_inv] at this

/-- If `ϖ^{-f} k ϖ^f` is a scalar multiple of an element of `K`, it lies in `K`. -/
theorem mem_conjIntegral_of_conj_eq_scalar_mul {ϖ : Fˣ} {f : Fin (m + 1) → ℤ}
    {k k' : GeneralLinear (m + 1) F} (hk : k ∈ integralSubgroup v.integer m)
    (hk' : k' ∈ integralSubgroup v.integer m) {a : Fˣ}
    (h : (torus ϖ f)⁻¹ * k * torus ϖ f = GeneralLinear.scalar a * k') :
    k ∈ conjIntegral v ϖ f := by
  have e1 : v (((torus ϖ f)⁻¹ * k * torus ϖ f).val.det) = 1 := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
    exact valuation_det_eq_one hk
  have e2 : v ((GeneralLinear.scalar a * k').val.det) = v (a : F) ^ (m + 1) := by
    rw [← diagonalUnits_const_eq_scalar, Units.val_mul, Matrix.det_mul, diagonalUnits_val,
      Matrix.det_diagonal, map_mul, valuation_det_eq_one hk', mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, map_pow]
  rw [h, e2] at e1
  have ha : v (a : F) = 1 := (pow_eq_one_iff.1 e1).resolve_right (Nat.succ_ne_zero m)
  rw [mem_conjIntegral]
  refine ⟨hk, ?_⟩
  rw [h, ← diagonalUnits_const_eq_scalar]
  exact mul_mem (diagonalUnits_mem v _ fun _ => ha) hk'

/-! ### Torus conjugation of the splitting (Kazhdan–Patterson, Proposition 3.2) -/

theorem t_inv_conj_nU (b : Multiplicative (Fin (m + 1) → ℤ)) (u : upperUnipotent (m + 1) F)
    (h : (torus M.ϖ (M.n • Multiplicative.toAdd b))⁻¹ * u.val *
      torus M.ϖ (M.n • Multiplicative.toAdd b) ∈ upperUnipotent (m + 1) F) :
    (M.t b)⁻¹ * M.nU u * M.t b = M.nU ⟨_, h⟩ := by
  have h' : M.proj (M.t b)⁻¹ * u.val * (M.proj (M.t b)⁻¹)⁻¹ ∈ upperUnipotent (m + 1) F := by
    rwa [map_inv, inv_inv, M.proj_t]
  have := M.conj_nU (M.t b)⁻¹ u h'
  rw [inv_inv] at this
  rw [this]
  congr 1
  apply Subtype.ext
  simp [M.proj_t]

theorem t_inv_conj_nL (b : Multiplicative (Fin (m + 1) → ℤ)) (y : lowerUnipotent (m + 1) F)
    (h : (torus M.ϖ (M.n • Multiplicative.toAdd b))⁻¹ * y.val *
      torus M.ϖ (M.n • Multiplicative.toAdd b) ∈ lowerUnipotent (m + 1) F) :
    (M.t b)⁻¹ * M.nL y * M.t b = M.nL ⟨_, h⟩ := by
  have h' : M.proj (M.t b)⁻¹ * y.val * (M.proj (M.t b)⁻¹)⁻¹ ∈ lowerUnipotent (m + 1) F := by
    rwa [map_inv, inv_inv, M.proj_t]
  have := M.conj_nL (M.t b)⁻¹ y h'
  rw [inv_inv] at this
  rw [this]
  congr 1
  apply Subtype.ext
  simp [M.proj_t]

/-- **Kazhdan–Patterson, Proposition 3.2.** For an antitone exponent, conjugation by `t b` is
compatible with the splitting `κ` on the integral matrices that stay integral. -/
theorem t_inv_mul_κ_mul_t_of_antitone (b : Multiplicative (Fin (m + 1) → ℤ))
    (hb : Antitone (M.n • Multiplicative.toAdd b))
    (k : conjIntegral v M.ϖ (M.n • Multiplicative.toAdd b)) :
    (M.t b)⁻¹ * M.κ (conjIntegralIncl M.ϖ _ k) * M.t b = M.κ (conjIntegralConj M.ϖ _ k) := by
  have hϖ1 : v (M.ϖ : F) ≤ 1 := M.hϖ.1.le
  let φ₁ : conjIntegral v M.ϖ (M.n • Multiplicative.toAdd b) →* E :=
    (MulAut.conj (M.t b)⁻¹).toMonoidHom.comp (M.κ.comp (conjIntegralIncl M.ϖ _))
  let φ₂ : conjIntegral v M.ϖ (M.n • Multiplicative.toAdd b) →* E :=
    M.κ.comp (conjIntegralConj M.ϖ _)
  have hφ₁ : ∀ x, φ₁ x = (M.t b)⁻¹ * M.κ (conjIntegralIncl M.ϖ _ x) * M.t b := fun x => by
    simp only [φ₁, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  have key : ∀ g (hg : g ∈ conjIntegral v M.ϖ (M.n • Multiplicative.toAdd b)),
      (M.t b)⁻¹ * M.κ (conjIntegralIncl M.ϖ _ ⟨g, hg⟩) * M.t b =
        M.κ (conjIntegralConj M.ϖ _ ⟨g, hg⟩) →
      g ∈ (MonoidHom.eqLocus φ₁ φ₂).map (conjIntegral v M.ϖ _).subtype :=
    fun g hg h => ⟨⟨g, hg⟩, (hφ₁ _).trans h, rfl⟩
  have hle : conjIntegral v M.ϖ (M.n • Multiplicative.toAdd b) ≤
      (MonoidHom.eqLocus φ₁ φ₂).map (conjIntegral v M.ϖ _).subtype := by
    refine conjIntegral_le hϖ1 hb ?_ ?_ ?_
    · intro y hy hint
      have hyK := lowerUnipotent_mem_conjIntegral hϖ1 hb hy hint
      refine key y hyK ?_
      rw [← M.nL_eq_κ ⟨y, hy⟩ (conjIntegralIncl M.ϖ _ ⟨y, hyK⟩) rfl,
        M.t_inv_conj_nL b ⟨y, hy⟩ (torus_inv_conj_mem_lowerUnipotent _ _ hy)]
      exact M.nL_eq_κ _ _ rfl
    · intro d hd
      have hdK := diagonalUnits_mem_conjIntegral (v := v) M.ϖ (M.n • Multiplicative.toAdd b) hd
      refine key _ hdK ?_
      have e1 : conjIntegralIncl M.ϖ _ ⟨diagonalUnits d, hdK⟩ =
          ⟨diagonalUnits d, diagonalUnits_mem v d hd⟩ := rfl
      have e2 : conjIntegralConj M.ϖ _ ⟨diagonalUnits d, hdK⟩ =
          ⟨diagonalUnits d, diagonalUnits_mem v d hd⟩ :=
        Subtype.ext (torus_inv_mul_diagonalUnits_mul_torus _ _ _)
      rw [e1, e2, mul_assoc, ← M.t_comm_κ b d (diagonalUnits_mem v d hd), ← mul_assoc,
        inv_mul_cancel, one_mul]
    · intro u hu huK
      refine key u huK ?_
      rw [← M.nU_eq_κ ⟨u, hu⟩ (conjIntegralIncl M.ϖ _ ⟨u, huK⟩) rfl,
        M.t_inv_conj_nU b ⟨u, hu⟩ (torus_inv_conj_mem_upperUnipotent _ _ hu)]
      exact M.nU_eq_κ _ _ rfl
  obtain ⟨k', hk', hkk'⟩ := Subgroup.mem_map.1 (hle k.2)
  have hk'' : k' = k := Subtype.ext hkk'
  subst hk''
  have h : φ₁ k' = φ₂ k' := hk'
  rw [hφ₁] at h
  exact h

/-- **Consistency for an antitone exponent.** -/
theorem χ_eq_one_of_t_conj_of_antitone (b : Multiplicative (Fin (m + 1) → ℤ))
    (hb : Antitone (M.n • Multiplicative.toAdd b)) (k k' : integralSubgroup v.integer m) (c : C)
    (h : (M.t b)⁻¹ * M.κ k * M.t b = M.ζ c * M.κ k') : M.χ c = 1 := by
  obtain ⟨a, ha⟩ := M.proj_ζ c
  have hproj := congrArg M.proj h
  simp only [map_mul, map_inv, M.proj_t, M.proj_κ, ha] at hproj
  have hkK := mem_conjIntegral_of_conj_eq_scalar_mul k.2 k'.2 hproj
  have := M.t_inv_mul_κ_mul_t_of_antitone b hb ⟨k, hkK⟩
  have e : conjIntegralIncl M.ϖ _ ⟨(k : GeneralLinear (m + 1) F), hkK⟩ = k := rfl
  rw [e, h] at this
  apply M.χ_eq_one c (conjIntegralConj M.ϖ _ ⟨k, hkK⟩ * k'⁻¹)
  rw [map_mul, map_inv, ← this, mul_inv_cancel_right]

/-- **Consistency.** If `t b⁻¹ κ(k) t b = ζ(c) κ(k')` with `k, k'` integral, then `χ(c) = 1`. This
is what makes the coset functions on `κ(K) t b ζ(C) κ(K)` well defined. -/
theorem χ_eq_one_of_t_conj (b : Multiplicative (Fin (m + 1) → ℤ))
    (k k' : integralSubgroup v.integer m) (c : C)
    (h : (M.t b)⁻¹ * M.κ k * M.t b = M.ζ c * M.κ k') : M.χ c = 1 := by
  obtain ⟨w, hw⟩ : ∃ w : Equiv.Perm (Fin (m + 1)), Antitone (Multiplicative.toAdd b ∘ w) := by
    refine ⟨Tuple.sort (fun i => -(Multiplicative.toAdd b i)), fun i j hij => ?_⟩
    have := Tuple.monotone_sort (fun i => -(Multiplicative.toAdd b i)) hij
    simp only [Function.comp_apply] at this ⊢
    linarith
  have hwK := permutation_mem_integralSubgroup (v := v) w
  let P : integralSubgroup v.integer m := ⟨_, hwK⟩
  have hP : (M.κ P)⁻¹ * M.t b * M.κ P =
      M.t (Multiplicative.ofAdd (Multiplicative.toAdd b ∘ w)) := M.perm_conj_t w hwK b
  refine M.χ_eq_one_of_t_conj_of_antitone (Multiplicative.ofAdd (Multiplicative.toAdd b ∘ w))
    ?_ (P⁻¹ * k * P) (P⁻¹ * k' * P) c ?_
  · intro i j hij
    simp only [toAdd_ofAdd, Pi.smul_apply, Function.comp_apply]
    exact nsmul_le_nsmul_right (hw hij) _
  · have hz : (M.κ P)⁻¹ * M.ζ c = M.ζ c * (M.κ P)⁻¹ := (M.ζ_comm c _).symm
    rw [← hP]
    simp only [map_mul, map_inv]
    calc ((M.κ P)⁻¹ * M.t b * M.κ P)⁻¹ * ((M.κ P)⁻¹ * M.κ k * M.κ P) *
          ((M.κ P)⁻¹ * M.t b * M.κ P)
        = (M.κ P)⁻¹ * ((M.t b)⁻¹ * M.κ k * M.t b) * M.κ P := by group
      _ = (M.κ P)⁻¹ * M.ζ c * M.κ k' * M.κ P := by rw [h]; group
      _ = M.ζ c * (M.κ P)⁻¹ * M.κ k' * M.κ P := by rw [hz]
      _ = M.ζ c * ((M.κ P)⁻¹ * M.κ k' * M.κ P) := by group

/-- The value of the spherical vector on an Iwasawa-form element is well defined. -/
theorem value_eq (ω : Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ)
    (hω : ω (Multiplicative.ofAdd 1) = M.χ M.tC)
    {x x' : upperUnipotent (m + 1) F} {b b' : Multiplicative (Fin (m + 1) → ℤ)} {c c' : C}
    {k k' : integralSubgroup v.integer m}
    (h : M.nU x * M.t b * M.ζ c * M.κ k = M.nU x' * M.t b' * M.ζ c' * M.κ k') :
    M.χ c * ω b = M.χ c' * ω b' := by
  obtain ⟨a, ha⟩ := M.proj_ζ c
  obtain ⟨a', ha'⟩ := M.proj_ζ c'
  obtain ⟨j, u, hu, hau⟩ := M.scalar_eq_torus_mul a
  obtain ⟨j', u', hu', hau'⟩ := M.scalar_eq_torus_mul a'
  -- the exponents agree
  have hproj := congrArg M.proj h
  simp only [map_mul, M.proj_nU, M.proj_t, M.proj_κ, ha, ha', hau, hau'] at hproj
  have hexp : M.n • Multiplicative.toAdd b + (fun _ => j) =
      M.n • Multiplicative.toAdd b' + (fun _ => j') := by
    refine iwasawa_exponent_unique M.hϖ x.2 x'.2
      (mul_mem (diagonalUnits_mem v _ fun _ => hu) k.2)
      (mul_mem (diagonalUnits_mem v _ fun _ => hu') k'.2) ?_
    rw [torus_add, torus_add]
    simpa only [mul_assoc] using hproj
  set B := Multiplicative.toAdd b
  set B' := Multiplicative.toAdd b'
  have hB : B = B' + fun _ => B 0 - B' 0 := by
    funext i
    have h1 := congrFun hexp i
    have h0 := congrFun hexp 0
    simp only [Pi.add_apply] at h1 h0
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at h1 h0
    have hn : (M.n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 M.n_ne_zero
    have : (M.n : ℤ) * (B i - B' i) = M.n * (B 0 - B' 0) := by linarith
    have := mul_left_cancel₀ hn this
    simp only [Pi.add_apply]
    linarith
  set d := B 0 - B' 0
  have hconst : (fun _ : Fin (m + 1) => d) = d • (1 : Fin (m + 1) → ℤ) := by
    funext i
    simp
  have htb : M.t b = M.t b' * M.ζ (M.tC ^ d) := by
    rw [map_zpow, M.ζ_tC, ← map_zpow, ← map_mul, ← ofAdd_zsmul, ← hconst]
    change M.t (Multiplicative.ofAdd B) = _
    rw [hB]
    rfl
  have hωb : ω b = ω b' * M.χ M.tC ^ d := by
    rw [← hω, ← map_zpow, ← map_mul, ← ofAdd_zsmul, ← hconst]
    change ω (Multiplicative.ofAdd B) = _
    rw [hB]
    rfl
  -- the unipotent discrepancy
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = M.tC ^ d * c := ⟨_, rfl⟩
  have h' : (M.t b')⁻¹ * M.nU (x'⁻¹ * x) * M.t b' = M.ζ (c' * c₁⁻¹) * M.κ (k' * k⁻¹) := by
    rw [htb] at h
    have e1 : M.ζ (c' * c₁⁻¹) * M.κ (k' * k⁻¹) =
        M.ζ c' * (M.ζ c₁)⁻¹ * (M.κ k' * (M.κ k)⁻¹) := by
      rw [map_mul M.ζ, map_inv M.ζ, map_mul M.κ, map_inv M.κ]
    rw [e1]
    calc (M.t b')⁻¹ * M.nU (x'⁻¹ * x) * M.t b'
        = (M.t b')⁻¹ * (M.nU x')⁻¹ * (M.nU x * (M.t b' * M.ζ (M.tC ^ d)) * M.ζ c * M.κ k) *
            (M.κ k)⁻¹ * (M.ζ c₁)⁻¹ := by
          rw [hc₁]
          simp only [map_mul, map_inv, mul_inv_rev]
          group
      _ = (M.t b')⁻¹ * (M.nU x')⁻¹ * (M.nU x' * M.t b' * M.ζ c' * M.κ k') *
            (M.κ k)⁻¹ * (M.ζ c₁)⁻¹ := by rw [h]
      _ = M.ζ c' * M.κ k' * (M.κ k)⁻¹ * (M.ζ c₁)⁻¹ := by group
      _ = M.ζ c' * (M.ζ c₁)⁻¹ * (M.κ k' * (M.κ k)⁻¹) := by
          rw [← map_inv M.ζ c₁]
          simp only [mul_assoc]
          rw [M.ζ_comm c₁⁻¹ (M.κ k' * (M.κ k)⁻¹)]
          simp only [mul_assoc]
  obtain ⟨w, hw, hwval⟩ := M.conj_nU_diag (M.t b')⁻¹ _ (M.proj_t_inv_eq_diagonalUnits b')
    (x'⁻¹ * x)
  rw [inv_inv] at hw
  rw [hw] at h'
  obtain ⟨a'', ha''⟩ := M.proj_ζ (c' * c₁⁻¹)
  have hwproj := congrArg M.proj h'
  rw [map_mul, M.proj_nU, ha'', M.proj_κ] at hwproj
  have hwK : (w : GeneralLinear (m + 1) F) ∈ integralSubgroup v.integer m :=
    mem_integral_of_unipotent_eq_scalar_mul w.2 (k' * k⁻¹).2 hwproj
  rw [M.nU_eq_κ w ⟨w, hwK⟩ rfl] at h'
  have hχ : M.χ (c' * c₁⁻¹) = 1 := by
    apply M.χ_eq_one _ ((⟨w, hwK⟩ : integralSubgroup v.integer m) * (k' * k⁻¹)⁻¹)
    rw [map_mul M.κ, h', map_inv M.κ, mul_inv_cancel_right]
  rw [map_mul, map_inv, mul_inv_eq_one] at hχ
  rw [hωb, hχ, hc₁, map_mul, map_zpow]
  ac_rfl


/-! ### The spherical vector -/

/-- `g` has an Iwasawa form `nU(x) t(b) ζ(c) κ(k)`. -/
def IsIwasawaForm (g : E) : Prop :=
  ∃ p : upperUnipotent (m + 1) F × Multiplicative (Fin (m + 1) → ℤ) × C ×
      integralSubgroup v.integer m,
    g = M.nU p.1 * M.t p.2.1 * M.ζ p.2.2.1 * M.κ p.2.2.2

/-- The spherical vector attached to a character `ω` of the lattice: it has value `χ(c) ω(b)` at
`nU(x) t(b) ζ(c) κ(k)` and vanishes elsewhere. -/
def sphericalVector (ω : Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ) (g : E) : ℂ := by
  classical
  exact if h : M.IsIwasawaForm g then ((M.χ h.choose.2.2.1 * ω h.choose.2.1 : ℂˣ) : ℂ) else 0

variable (ω : Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ)

theorem sphericalVector_apply (hω : ω (Multiplicative.ofAdd 1) = M.χ M.tC)
    (x : upperUnipotent (m + 1) F) (b : Multiplicative (Fin (m + 1) → ℤ)) (c : C)
    (k : integralSubgroup v.integer m) :
    M.sphericalVector ω (M.nU x * M.t b * M.ζ c * M.κ k) = ((M.χ c * ω b : ℂˣ) : ℂ) := by
  have hf : M.IsIwasawaForm (M.nU x * M.t b * M.ζ c * M.κ k) := ⟨(x, b, c, k), rfl⟩
  rw [sphericalVector, dite_eq_left_of_eq_true (eq_true hf)]
  rw [M.value_eq ω hω hf.choose_spec.symm]

theorem sphericalVector_of_not (g : E) (hg : ¬ M.IsIwasawaForm g) :
    M.sphericalVector ω g = 0 := by
  rw [sphericalVector, dite_eq_right_of_eq_false (eq_false hg)]

/-- Functions transforming like the spherical vector under `nU` on the left, `κ` on the right,
the central `ζ`, and integral diagonal elements on the left. -/
structure IsSemiSpherical (Φ : E → ℂ) : Prop where
  nU_mul : ∀ x g, Φ (M.nU x * g) = Φ g
  mul_κ : ∀ g k, Φ (g * M.κ k) = Φ g
  ζ_mul : ∀ c g, Φ (M.ζ c * g) = M.χ c * Φ g
  diag_mul : ∀ (d : Fin (m + 1) → Fˣ) (hd : diagonalUnits d ∈ integralSubgroup v.integer m) g,
    Φ (M.κ ⟨_, hd⟩ * g) = Φ g

/-- Every element either has an Iwasawa form or is killed by all semi-spherical functions. -/
theorem isIwasawaForm_or_eq_zero (g : E) :
    M.IsIwasawaForm g ∨ ∀ Φ, M.IsSemiSpherical Φ → Φ g = 0 := by
  obtain ⟨u, hu, lam, k, hk, hg⟩ := exists_iwasawa M.hϖ (M.proj g)
  set e := (M.nU ⟨u, hu⟩)⁻¹ * g * (M.κ ⟨k, hk⟩)⁻¹
  have hge : g = M.nU ⟨u, hu⟩ * e * M.κ ⟨k, hk⟩ := by simp [e, mul_assoc]
  have he : M.proj e = torus M.ϖ lam := by
    simp only [e, map_mul, map_inv, M.proj_nU, M.proj_κ, hg]
    group
  rcases M.dichotomy e lam he with ⟨d, hd, c, hce, hc⟩ | ⟨b, c, k', hbe⟩
  · right
    intro Φ hΦ
    have h1 : Φ e = M.χ c * Φ e := by
      rw [← hΦ.ζ_mul, ← hce, ← map_inv M.κ, hΦ.mul_κ, hΦ.diag_mul]
    have h2 : Φ e = 0 := by
      have : ((M.χ c : ℂ) - 1) * Φ e = 0 := by rw [sub_mul, ← h1, one_mul, sub_self]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (Units.ext (sub_eq_zero.1 h)) hc
      · exact h
    rw [hge, hΦ.mul_κ, hΦ.nU_mul, h2]
  · left
    refine ⟨(⟨u, hu⟩, b, c, k' * ⟨k, hk⟩), ?_⟩
    show g = M.nU ⟨u, hu⟩ * M.t b * M.ζ c * M.κ (k' * ⟨k, hk⟩)
    rw [hge, hbe, map_mul]
    group

theorem isIwasawaForm_nU_mul_iff (x : upperUnipotent (m + 1) F) (g : E) :
    M.IsIwasawaForm (M.nU x * g) ↔ M.IsIwasawaForm g := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨(x⁻¹ * p.1, p.2), ?_⟩
    show g = M.nU (x⁻¹ * p.1) * M.t p.2.1 * M.ζ p.2.2.1 * M.κ p.2.2.2
    calc g = M.nU x⁻¹ * (M.nU x * g) := by rw [map_inv, inv_mul_cancel_left]
      _ = _ := by rw [hp, map_mul]; simp only [mul_assoc]
  · rintro ⟨p, rfl⟩
    exact ⟨(x * p.1, p.2), by simp [mul_assoc]⟩

theorem isIwasawaForm_mul_κ_iff (g : E) (k : integralSubgroup v.integer m) :
    M.IsIwasawaForm (g * M.κ k) ↔ M.IsIwasawaForm g := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨(p.1, p.2.1, p.2.2.1, p.2.2.2 * k⁻¹), ?_⟩
    rw [map_mul, ← mul_assoc, ← hp, map_inv, mul_inv_cancel_right]
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, p.2.1, p.2.2.1, p.2.2.2 * k), by simp [mul_assoc]⟩

theorem ζ_mul_form (c : C) (x : upperUnipotent (m + 1) F) (b : Multiplicative (Fin (m + 1) → ℤ))
    (c' : C) (k : integralSubgroup v.integer m) :
    M.ζ c * (M.nU x * M.t b * M.ζ c' * M.κ k) = M.nU x * M.t b * M.ζ (c * c') * M.κ k := by
  rw [map_mul]
  have h1 := M.ζ_comm c (M.nU x * M.t b)
  calc M.ζ c * (M.nU x * M.t b * M.ζ c' * M.κ k)
      = (M.ζ c * (M.nU x * M.t b)) * M.ζ c' * M.κ k := by group
    _ = _ := by rw [h1]; group

theorem isIwasawaForm_ζ_mul_iff (c : C) (g : E) :
    M.IsIwasawaForm (M.ζ c * g) ↔ M.IsIwasawaForm g := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨(p.1, p.2.1, c⁻¹ * p.2.2.1, p.2.2.2), ?_⟩
    rw [← M.ζ_mul_form, ← hp, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, p.2.1, c * p.2.2.1, p.2.2.2), M.ζ_mul_form _ _ _ _ _⟩

theorem diag_mul_form (d : Fin (m + 1) → Fˣ) (hd : diagonalUnits d ∈ integralSubgroup v.integer m)
    (x : upperUnipotent (m + 1) F) (b : Multiplicative (Fin (m + 1) → ℤ))
    (c : C) (k : integralSubgroup v.integer m) :
    ∃ x' : upperUnipotent (m + 1) F, M.κ ⟨_, hd⟩ * (M.nU x * M.t b * M.ζ c * M.κ k) =
      M.nU x' * M.t b * M.ζ c * M.κ (⟨_, hd⟩ * k) := by
  obtain ⟨x', hx', -⟩ := M.conj_nU_diag (M.κ ⟨_, hd⟩) d (M.proj_κ _) x
  refine ⟨x', ?_⟩
  have h1 := M.t_comm_κ b d hd
  have h2 := M.ζ_comm c (M.κ ⟨_, hd⟩)
  rw [← hx', map_mul]
  set κD := M.κ ⟨_, hd⟩
  calc κD * (M.nU x * M.t b * M.ζ c * M.κ k)
      = κD * M.nU x * κD⁻¹ * (κD * M.t b) * M.ζ c * M.κ k := by group
    _ = κD * M.nU x * κD⁻¹ * (M.t b * κD) * M.ζ c * M.κ k := by rw [h1]
    _ = κD * M.nU x * κD⁻¹ * M.t b * (κD * M.ζ c) * M.κ k := by group
    _ = _ := by rw [← h2]; group

theorem isIwasawaForm_diag_mul_iff (d : Fin (m + 1) → Fˣ)
    (hd : diagonalUnits d ∈ integralSubgroup v.integer m) (g : E) :
    M.IsIwasawaForm (M.κ ⟨_, hd⟩ * g) ↔ M.IsIwasawaForm g := by
  have hd' : diagonalUnits d⁻¹ ∈ integralSubgroup v.integer m := by
    rw [map_inv]; exact inv_mem hd
  have hinv : M.κ ⟨_, hd'⟩ * M.κ ⟨_, hd⟩ = 1 := by
    rw [← map_mul]
    convert map_one M.κ
    apply Subtype.ext
    simp
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨x', hx'⟩ := M.diag_mul_form d⁻¹ hd' p.1 p.2.1 p.2.2.1 p.2.2.2
    refine ⟨(x', p.2.1, p.2.2.1, ⟨diagonalUnits d⁻¹, hd'⟩ * p.2.2.2), ?_⟩
    show g = M.nU x' * M.t p.2.1 * M.ζ p.2.2.1 * M.κ (⟨diagonalUnits d⁻¹, hd'⟩ * p.2.2.2)
    rw [← hx', ← hp, ← mul_assoc, hinv, one_mul]
  · rintro ⟨p, rfl⟩
    obtain ⟨x', hx'⟩ := M.diag_mul_form d hd p.1 p.2.1 p.2.2.1 p.2.2.2
    exact ⟨(x', p.2.1, p.2.2.1, ⟨_, hd⟩ * p.2.2.2), hx'⟩

theorem isSemiSpherical_sphericalVector (hω : ω (Multiplicative.ofAdd 1) = M.χ M.tC) :
    M.IsSemiSpherical (M.sphericalVector ω) where
  nU_mul x g := by
    by_cases hg : M.IsIwasawaForm g
    · obtain ⟨p, rfl⟩ := hg
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, M.sphericalVector_apply ω hω,
        M.sphericalVector_apply ω hω]
    · rw [M.sphericalVector_of_not ω _ hg, M.sphericalVector_of_not ω _
        ((M.isIwasawaForm_nU_mul_iff x g).not.2 hg)]
  mul_κ g k := by
    by_cases hg : M.IsIwasawaForm g
    · obtain ⟨p, rfl⟩ := hg
      rw [mul_assoc _ (M.κ _), ← map_mul, M.sphericalVector_apply ω hω,
        M.sphericalVector_apply ω hω]
    · rw [M.sphericalVector_of_not ω _ hg, M.sphericalVector_of_not ω _
        ((M.isIwasawaForm_mul_κ_iff g k).not.2 hg)]
  ζ_mul c g := by
    by_cases hg : M.IsIwasawaForm g
    · obtain ⟨p, rfl⟩ := hg
      rw [M.ζ_mul_form, M.sphericalVector_apply ω hω, M.sphericalVector_apply ω hω, map_mul]
      push_cast
      ring
    · rw [M.sphericalVector_of_not ω _ hg, M.sphericalVector_of_not ω _
        ((M.isIwasawaForm_ζ_mul_iff c g).not.2 hg), mul_zero]
  diag_mul d hd g := by
    by_cases hg : M.IsIwasawaForm g
    · obtain ⟨p, rfl⟩ := hg
      obtain ⟨x', hx'⟩ := M.diag_mul_form d hd p.1 p.2.1 p.2.2.1 p.2.2.2
      rw [hx', M.sphericalVector_apply ω hω, M.sphericalVector_apply ω hω]
    · rw [M.sphericalVector_of_not ω _ hg, M.sphericalVector_of_not ω _
        ((M.isIwasawaForm_diag_mul_iff d hd g).not.2 hg)]

theorem t_mul_form (b : Multiplicative (Fin (m + 1) → ℤ)) (x : upperUnipotent (m + 1) F)
    (b' : Multiplicative (Fin (m + 1) → ℤ)) (c : C) (k : integralSubgroup v.integer m) :
    ∃ x' : upperUnipotent (m + 1) F, M.t b * (M.nU x * M.t b' * M.ζ c * M.κ k) =
      M.nU x' * M.t (b * b') * M.ζ c * M.κ k := by
  obtain ⟨x', hx', -⟩ := M.t_conj_nU b x
  refine ⟨x', ?_⟩
  rw [← hx', map_mul]
  group

theorem sphericalVector_t_mul (hω : ω (Multiplicative.ofAdd 1) = M.χ M.tC)
    (b : Multiplicative (Fin (m + 1) → ℤ)) (g : E) :
    M.sphericalVector ω (M.t b * g) = ω b * M.sphericalVector ω g := by
  by_cases hg : M.IsIwasawaForm g
  · obtain ⟨p, rfl⟩ := hg
    obtain ⟨x', hx'⟩ := M.t_mul_form b p.1 p.2.1 p.2.2.1 p.2.2.2
    rw [hx', M.sphericalVector_apply ω hω, M.sphericalVector_apply ω hω, map_mul]
    push_cast
    ring
  · have hg' : ¬ M.IsIwasawaForm (M.t b * g) := by
      rintro ⟨p, hp⟩
      apply hg
      obtain ⟨x', hx'⟩ := M.t_mul_form b⁻¹ p.1 p.2.1 p.2.2.1 p.2.2.2
      refine ⟨(x', b⁻¹ * p.2.1, p.2.2.1, p.2.2.2), ?_⟩
      rw [← hx', ← hp, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [M.sphericalVector_of_not ω _ hg, M.sphericalVector_of_not ω _ hg', mul_zero]

/-- Uniqueness of the spherical vector: a semi-spherical function transforming by `ω` under
`t` is a multiple of the spherical vector. -/
theorem eq_mul_sphericalVector (hω : ω (Multiplicative.ofAdd 1) = M.χ M.tC) {Φ : E → ℂ}
    (hΦ : M.IsSemiSpherical Φ) (ht : ∀ b g, Φ (M.t b * g) = ω b * Φ g) (g : E) :
    Φ g = Φ 1 * M.sphericalVector ω g := by
  rcases M.isIwasawaForm_or_eq_zero g with ⟨p, rfl⟩ | h
  · rw [M.sphericalVector_apply ω hω, hΦ.mul_κ, mul_assoc, hΦ.nU_mul, ht,
      ← mul_one (M.ζ p.2.2.1), hΦ.ζ_mul]
    push_cast
    ring
  · rw [h Φ hΦ, h _ (M.isSemiSpherical_sphericalVector ω hω), mul_zero]

end CoverSphericalModel

end Langlands.KazhdanPatterson
