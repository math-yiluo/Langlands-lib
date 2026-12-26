import Langlands.Endoscopy.Rigid.SL2RigidRestriction
import Langlands.Endoscopy.Rigid.QuotientMapSurjective
import Langlands.Endoscopy.Rigid.ClassMapProof
import Langlands.ClassFieldTheory.Local.HilbertSymbol
import Langlands.LocalField.ResidueNormalization
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ShrinkTransport

/-! # A rigid `SL₂` cocycle with non-trivial restriction to `u` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.SL2

open _root_.Matrix TwistedConjugacy

universe u

section Arithmetic

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The uniformizer is not a square: its order `1` is odd. -/
theorem uniformizer_not_isSquare : ¬ IsSquare (LocalField.uniformizer F) := by
  rintro ⟨a, ha⟩
  have h := congrArg (FML.ord F) ha
  rw [FML.ord_mul, LocalField.ord_uniformizer] at h
  generalize FML.ord F a = v at h
  cases v with
  | top => simp at h
  | coe n =>
    have he : n + n = 1 := WithTop.coe_injective (by simpa using h.symm)
    omega

/-- A value not represented by the norm form `x² - ϖ y²` of `F(√ϖ)`, for the uniformizer `ϖ`:
the Hilbert symbol `(ϖ, ·)` is non-trivial, computed on the universe-zero model of `F`. -/
theorem exists_not_sq_sub_mul_sq [CharZero F] :
    ∃ b : F, ∀ x y : F, x ^ 2 - LocalField.uniformizer F * y ^ 2 ≠ b := by
  let : Small.{0} F := LocalFieldTheory.smallLocalField F
  let : ValuativeRel (Shrink.{0} F) := LocalFieldTheory.shrinkLocalFieldValuativeRel F
  have : IsNonarchimedeanLocalField (Shrink.{0} F) :=
    LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField F
  let e : Shrink.{0} F ≃+* F := Shrink.ringEquiv F
  have : CharZero (Shrink.{0} F) := RingHom.charZero e.toRingHom
  have ha0 : e.symm (LocalField.uniformizer F) ≠ 0 :=
    (map_ne_zero e.symm).mpr (LocalField.uniformizer_ne_zero F)
  have hns : ¬ IsSquare ((Units.mk0 _ ha0 : (Shrink.{0} F)ˣ) : Shrink.{0} F) := by
    rintro ⟨r, hr⟩
    apply uniformizer_not_isSquare F
    refine ⟨e r, ?_⟩
    have := congrArg e hr
    rwa [Units.val_mk0, RingEquiv.apply_symm_apply, map_mul] at this
  obtain ⟨b, hb⟩ := LocalClassField.exists_hilbertSymbol_eq_neg_one hns
  have hb' := (LocalClassField.hilbertSymbol_eq_neg_one_iff _ _).mp hb
  refine ⟨e b, fun x y hxy => hb' ⟨e.symm x, e.symm y, e.injective ?_⟩⟩
  simp only [Units.val_mk0, map_sub, map_mul, map_pow, RingEquiv.apply_symm_apply]
  exact hxy

variable {F}

/-- A non-square `ϖ` makes `x² - ϖ y²` anisotropic. -/
theorem eq_zero_of_sq_sub_mul_sq_eq_zero {k : Type*} [Field k] {p : k} (hp : ¬ IsSquare p)
    {x y : k} (h : x ^ 2 - p * y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    exact ⟨by simpa using h, rfl⟩
  · exact (hp ⟨x / y, by field_simp; linear_combination -h⟩).elim

/-- If `P² - ϖ Q² = b (R² - ϖ S²)` with `ϖ` a non-square and `b` not represented by
`x² - ϖ y²`, then all four coordinates vanish. -/
theorem eq_zero_of_norm_eq_mul_norm {k : Type*} [Field k] {p b : k} (hp : ¬ IsSquare p)
    (hb : ∀ x y : k, x ^ 2 - p * y ^ 2 ≠ b) {P Q R S : k}
    (h : P ^ 2 - p * Q ^ 2 = b * (R ^ 2 - p * S ^ 2)) : P = 0 ∧ Q = 0 ∧ R = 0 ∧ S = 0 := by
  by_cases hN : R ^ 2 - p * S ^ 2 = 0
  · obtain ⟨hR, hS⟩ := eq_zero_of_sq_sub_mul_sq_eq_zero hp hN
    rw [hN, mul_zero] at h
    obtain ⟨hP, hQ⟩ := eq_zero_of_sq_sub_mul_sq_eq_zero hp h
    exact ⟨hP, hQ, hR, hS⟩
  · refine (hb ((P * R - p * Q * S) / (R ^ 2 - p * S ^ 2))
      ((Q * R - P * S) / (R ^ 2 - p * S ^ 2)) ?_).elim
    field_simp
    linear_combination (R ^ 2 - p * S ^ 2) * h

end Arithmetic

section Quotient

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The Galois action on `SL₂(K) ⧸ μ₂`, induced by the entrywise action on `SL₂(K)`. -/
@[instance_reducible] def quotientAction :
    MulDistribMulAction (K ≃ₐ[F] K) (SpecialLinearGroup (Fin 2) K ⧸ center) := by
  let e (σ : K ≃ₐ[F] K) := QuotientGroup.map center center
    (MulDistribMulAction.toMonoidHom (SpecialLinearGroup (Fin 2) K) σ)
    (fun {b} hb => smul_mem_center σ b hb)
  refine { smul := fun σ x => e σ x
           one_smul := ?_
           mul_smul := ?_
           smul_one := fun σ => map_one (e σ)
           smul_mul := fun σ => map_mul (e σ) }
  · intro σ τ x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective center x
    exact congrArg (QuotientGroup.mk' center) (mul_smul σ τ a)
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective center x
    exact congrArg (QuotientGroup.mk' center) (one_smul _ a)

attribute [local instance] quotientAction

theorem smul_mk (σ : K ≃ₐ[F] K) (g : SpecialLinearGroup (Fin 2) K) :
    σ • (QuotientGroup.mk g : SpecialLinearGroup (Fin 2) K ⧸ center) =
      QuotientGroup.mk (σ • g) :=
  rfl

/-- Conjugation by a central element of `SL₂(K)` is trivial on all matrices. -/
theorem conj_of_mem_center {A : SpecialLinearGroup (Fin 2) K} (hA : A ∈ center)
    (Y : Matrix (Fin 2) (Fin 2) K) :
    ((A⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Y * A = Y := by
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have h1 : ((A⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * A = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [mul_assoc, ← hr, ← (scalar_commute r (fun _ => Commute.all _ _) Y).eq, ← mul_assoc, hr, h1,
    one_mul]

/-- Two elements of `SL₂(K)` differing by a scalar `r` with `r² = 1` have the same image modulo
`μ₂`. -/
theorem mk_eq_mk_of_coe_eq_smul {A B : SpecialLinearGroup (Fin 2) K} {r : K}
    (h : (A : Matrix (Fin 2) (Fin 2) K) = r • (B : Matrix (Fin 2) (Fin 2) K)) (hr : r ^ 2 = 1) :
    (QuotientGroup.mk A : SpecialLinearGroup (Fin 2) K ⧸ center) = QuotientGroup.mk B := by
  rw [eq_comm, QuotientGroup.eq]
  refine Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨r, by simpa using hr, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, h, Matrix.mul_smul, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, scalar_apply, smul_one_eq_diagonal]

/-- The matrix `μ · [[0, b], [1, 0]]` of `SL₂(K)`, for `μ² b = -1`. -/
def quatMatrix (b μ : K) (h : μ ^ 2 * b = -1) : SpecialLinearGroup (Fin 2) K :=
  ⟨μ • !![0, b; 1, 0], by
    rw [det_smul]
    simp [det_fin_two]
    linear_combination -h⟩

theorem quatMatrix_coe (b μ : K) (h : μ ^ 2 * b = -1) :
    (quatMatrix b μ h : Matrix (Fin 2) (Fin 2) K) = μ • !![0, b; 1, 0] :=
  rfl

/-- The class of `μ · [[0, b], [1, 0]]` modulo `μ₂` is Galois invariant when `b ∈ F`. -/
theorem smul_mk_quatMatrix (b : F) (μ : K) (h : μ ^ 2 * algebraMap F K b = -1)
    (σ : K ≃ₐ[F] K) :
    σ • (QuotientGroup.mk (quatMatrix (algebraMap F K b) μ h) :
      SpecialLinearGroup (Fin 2) K ⧸ center) = QuotientGroup.mk (quatMatrix _ μ h) := by
  have hb : algebraMap F K b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    norm_num at h
  have hsq : σ μ ^ 2 = μ ^ 2 := by
    have := congrArg σ h
    rw [map_mul, map_pow, σ.commutes, map_neg, map_one, ← h] at this
    exact mul_right_cancel₀ hb this
  have hcoe : ((σ • quatMatrix (algebraMap F K b) μ h : SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) = σ μ • !![0, algebraMap F K b; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smul_apply, quatMatrix_coe]
  rw [smul_mk]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hs | hs
  · refine mk_eq_mk_of_coe_eq_smul (r := 1) ?_ (one_pow 2)
    rw [hcoe, hs, one_smul, quatMatrix_coe]
  · refine mk_eq_mk_of_coe_eq_smul (r := -1) ?_ (by norm_num)
    rw [hcoe, hs, quatMatrix_coe, smul_smul, neg_one_mul]

/-- The square of `μ · [[0, b], [1, 0]]` is `-1`, trivial modulo `μ₂`. -/
theorem mk_quatMatrix_mul_self (b μ : K) (h : μ ^ 2 * b = -1) :
    (QuotientGroup.mk (quatMatrix b μ h) : SpecialLinearGroup (Fin 2) K ⧸ center) *
      QuotientGroup.mk (quatMatrix b μ h) = 1 := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_one]
  refine mk_eq_mk_of_coe_eq_smul (r := -1) ?_ (by norm_num)
  rw [Matrix.SpecialLinearGroup.coe_mul, quatMatrix_coe, Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination h

variable [IsGalois F K]

omit [IsGalois F K] in
/-- An element whose square lies in `F` is moved at most by a sign. -/
theorem apply_eq_or_eq_neg {α : K} {a : F} (hα : α ^ 2 = algebraMap F K a) (σ : K ≃ₐ[F] K) :
    σ α = α ∨ σ α = -α :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hα, σ.commutes])

/-- A square root of a non-square of `F` is moved by some element of the Galois group. -/
theorem exists_apply_eq_neg {α : K} {a : F} (hα : α ^ 2 = algebraMap F K a)
    (ha : ¬ IsSquare a) : ∃ σ₀ : K ≃ₐ[F] K, σ₀ α = -α := by
  have hm : ¬ ∀ σ : K ≃ₐ[F] K, σ α = α := by
    intro h
    obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed α).mpr h
    exact ha ⟨c, (algebraMap F K).injective (by rw [map_mul, ← sq, hα])⟩
  obtain ⟨σ, hσ⟩ := not_forall.mp hm
  exact ⟨σ, (apply_eq_or_eq_neg hα σ).resolve_left hσ⟩

/-- An element fixed by the stabilizer of `α = √a` lies in `F + F α`. -/
theorem exists_eq_add_mul_of_fixed [CharZero K] {α : K} {a : F}
    (hα : α ^ 2 = algebraMap F K a) (ha : a ≠ 0) {σ₀ : K ≃ₐ[F] K} (hσ₀ : σ₀ α = -α) {x : K}
    (hx : ∀ σ : K ≃ₐ[F] K, σ α = α → σ x = x) :
    ∃ p q : F, x = algebraMap F K p + algebraMap F K q * α := by
  have hmove : ∀ σ : K ≃ₐ[F] K, σ α = -α → σ x = σ₀ x := by
    intro σ hσ
    have h1 : (σ₀⁻¹ * σ) α = α :=
      σ₀.injective (by rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, hσ, hσ₀])
    have := congrArg σ₀ (hx _ h1)
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
  have hu : ∀ τ : K ≃ₐ[F] K, τ (x + σ₀ x) = x + σ₀ x := by
    intro τ
    rw [map_add, ← AlgEquiv.mul_apply τ σ₀]
    rcases apply_eq_or_eq_neg hα τ with hτ | hτ
    · rw [hx τ hτ, hmove (τ * σ₀) (by rw [AlgEquiv.mul_apply, hσ₀, map_neg, hτ])]
    · rw [hmove τ hτ, hx (τ * σ₀) (by rw [AlgEquiv.mul_apply, hσ₀, map_neg, hτ, neg_neg]),
        add_comm]
  have hw : ∀ τ : K ≃ₐ[F] K, τ ((x - σ₀ x) * α) = (x - σ₀ x) * α := by
    intro τ
    rw [map_mul, map_sub, ← AlgEquiv.mul_apply τ σ₀]
    rcases apply_eq_or_eq_neg hα τ with hτ | hτ
    · rw [hx τ hτ, hmove (τ * σ₀) (by rw [AlgEquiv.mul_apply, hσ₀, map_neg, hτ]), hτ]
    · rw [hmove τ hτ, hx (τ * σ₀) (by rw [AlgEquiv.mul_apply, hσ₀, map_neg, hτ, neg_neg]), hτ]
      ring
  obtain ⟨u, hu'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hu
  obtain ⟨w, hw'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hw
  have ha' : algebraMap F K a ≠ 0 := (map_ne_zero _).mpr ha
  refine ⟨u / 2, w / (2 * a), ?_⟩
  rw [map_div₀, map_div₀, map_mul, map_ofNat, hu', hw']
  field_simp
  linear_combination (-(x - σ₀ x)) * hα

open Classical in
/-- The quaternion cocycle `Γ → SL₂(K)/μ₂`: trivial on the stabilizer of `α`, the class of `M`
elsewhere. -/
def quatCocycleFun (α : K) (M : SpecialLinearGroup (Fin 2) K) :
    (K ≃ₐ[F] K) → SpecialLinearGroup (Fin 2) K ⧸ center :=
  fun σ => if σ α = α then 1 else QuotientGroup.mk M

omit [IsGalois F K] in
open Classical in
theorem quatCocycleFun_mul [CharZero K] {α : K} {a : F} (hα : α ^ 2 = algebraMap F K a)
    (hα0 : α ≠ 0) {M : SpecialLinearGroup (Fin 2) K}
    (hM1 : ∀ σ : K ≃ₐ[F] K, σ • (QuotientGroup.mk M : SpecialLinearGroup (Fin 2) K ⧸ center) =
      QuotientGroup.mk M)
    (hM2 : (QuotientGroup.mk M : SpecialLinearGroup (Fin 2) K ⧸ center) * QuotientGroup.mk M = 1)
    (σ τ : K ≃ₐ[F] K) :
    quatCocycleFun α M (σ * τ) = quatCocycleFun α M σ * σ • quatCocycleFun α M τ := by
  have hneg : -α ≠ α := by
    intro h
    have h2 : (2 : K) * α = 0 := by linear_combination -h
    exact hα0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  simp only [quatCocycleFun]
  rcases apply_eq_or_eq_neg hα τ with hτ | hτ
  · rw [AlgEquiv.mul_apply, hτ, ite_eq_left rfl, smul_one, mul_one]
  · have hτ' : ¬ τ α = α := by rw [hτ]; exact hneg
    rw [ite_eq_right_of_eq_false _ _ (eq_false hτ'), hM1, AlgEquiv.mul_apply, hτ, map_neg]
    rcases apply_eq_or_eq_neg hα σ with hσ | hσ
    · rw [hσ, ite_eq_right_of_eq_false _ _ (eq_false hneg), ite_eq_left rfl, one_mul]
    · rw [hσ, neg_neg, ite_eq_left rfl, ite_eq_right_of_eq_false _ _ (eq_false hneg), hM2]

open Classical in
theorem isLocallyConstant_quatCocycleFun (α : K) (M : SpecialLinearGroup (Fin 2) K) :
    IsLocallyConstant (quatCocycleFun (F := F) α M) :=
  (isLocallyConstant_apply_galois (F := F) α).comp fun v => if v = α then 1 else QuotientGroup.mk M

/-- The quaternion cocycle is not a coboundary when `b` is not a norm from `F(α)`: otherwise the
non-zero singular matrix `g⁻¹ E₀₀ g` would satisfy descent equations forcing
`P² - a Q² = b (R² - a S²)` with `P, Q, R, S ∈ F` not all zero. -/
theorem not_coboundary [CharZero K] {α : K} {a : F} (hα : α ^ 2 = algebraMap F K a)
    (ha : ¬ IsSquare a) {b : F} (hb : ∀ x y : F, x ^ 2 - a * y ^ 2 ≠ b) {μ : K}
    (hμ : μ ^ 2 * algebraMap F K b = -1) :
    ¬ ∃ g : SpecialLinearGroup (Fin 2) K, ∀ σ : K ≃ₐ[F] K,
      quatCocycleFun α (quatMatrix (algebraMap F K b) μ hμ) σ =
        (QuotientGroup.mk g : SpecialLinearGroup (Fin 2) K ⧸ center)⁻¹ *
          σ • (QuotientGroup.mk g : SpecialLinearGroup (Fin 2) K ⧸ center) := by
  rintro ⟨g, hg⟩
  have hMcoe : ((quatMatrix (algebraMap F K b) μ hμ : SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) = μ • !![0, algebraMap F K b; 1, 0] := rfl
  set M := quatMatrix (algebraMap F K b) μ hμ with hM
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by simp⟩
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero_iff _ (algebraMap F K).injective] at hα
    exact ha0 hα
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    norm_num at hμ
  obtain ⟨σ₀, hσ₀⟩ := exists_apply_eq_neg hα ha
  have hne : σ₀ α ≠ α := by
    rw [hσ₀]
    intro h
    have h2 : (2 : K) * α = 0 := by linear_combination -h
    exact hα0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hc : ∀ N : Matrix (Fin 2) (Fin 2) K, (g : Matrix (Fin 2) (Fin 2) K) *
      (((g⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * N) = N := by
    intro N
    rw [← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  set Y : Matrix (Fin 2) (Fin 2) K :=
    ((g⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * unitMatrix *
      (g : Matrix (Fin 2) (Fin 2) K) with hY
  -- `Y` is twisted-invariant for the coboundary `σ ↦ g⁻¹ σ(g)`
  have hYmap : ∀ σ : K ≃ₐ[F] K, Y.map σ =
      (((g⁻¹ * σ • g)⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Y *
        ((g⁻¹ * σ • g : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
    intro σ
    have h1 : Y.map σ =
        (((σ • g)⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * unitMatrix *
          ((σ • g : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
      rw [hY, Matrix.map_mul, Matrix.map_mul, unitMatrix_map, ← smul_inv']
      rfl
    rw [h1, _root_.mul_inv_rev, inv_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, hY]
    simp only [mul_assoc]
    rw [hc, hc]
  have hC : ∀ σ : K ≃ₐ[F] K, (QuotientGroup.mk (g⁻¹ * σ • g) :
      SpecialLinearGroup (Fin 2) K ⧸ center) = quatCocycleFun α M σ := by
    intro σ
    rw [hg σ, smul_mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  -- invariance under the stabilizer of `α`
  have hfix : ∀ σ : K ≃ₐ[F] K, σ α = α → ∀ i j, σ (Y i j) = Y i j := by
    intro σ hσ i j
    have hcen : g⁻¹ * σ • g ∈ center := by
      rw [← QuotientGroup.eq_one_iff, hC σ]
      simp [quatCocycleFun, hσ]
    have := congrFun (congrFun (hYmap σ) i) j
    rw [conj_of_mem_center hcen] at this
    simpa using this
  -- the descent equation `M σ₀(Y) = Y M`
  have hZ : M⁻¹ * (g⁻¹ * σ₀ • g) ∈ center := by
    rw [← QuotientGroup.eq, hC σ₀]
    simp [quatCocycleFun, hne]
  obtain ⟨Z, hZc, hCZ⟩ : ∃ Z ∈ center, g⁻¹ * σ₀ • g = M * Z :=
    ⟨_, hZ, (mul_inv_cancel_left M _).symm⟩
  have hYσ₀ : Y.map σ₀ = ((M⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Y *
      (M : Matrix (Fin 2) (Fin 2) K) := by
    rw [hYmap σ₀, hCZ, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    have := conj_of_mem_center hZc
      (((M⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Y * M)
    simp only [mul_assoc] at this ⊢
    exact this
  have hMY : (M : Matrix (Fin 2) (Fin 2) K) * Y.map σ₀ = Y * M := by
    rw [hYσ₀, ← mul_assoc, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  rw [hMcoe, Matrix.smul_mul, Matrix.mul_smul] at hMY
  have hAY := smul_right_injective _ hμ0 hMY
  have e00 := congrFun (congrFun hAY 0) 0
  have e10 := congrFun (congrFun hAY 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  -- coordinates of the entries fixed by the stabilizer of `α`
  obtain ⟨P, Q, hPQ⟩ := exists_eq_add_mul_of_fixed hα ha0 hσ₀ (fun σ hσ => hfix σ hσ 0 0)
  obtain ⟨R, S, hRS⟩ := exists_eq_add_mul_of_fixed hα ha0 hσ₀ (fun σ hσ => hfix σ hσ 1 0)
  have h11 : Y 1 1 = algebraMap F K P - algebraMap F K Q * α := by
    rw [← e10, hPQ, map_add, map_mul, σ₀.commutes, σ₀.commutes, hσ₀]
    ring
  have h01 : Y 0 1 = algebraMap F K b * (algebraMap F K R - algebraMap F K S * α) := by
    rw [← e00, hRS, map_add, map_mul, σ₀.commutes, σ₀.commutes, hσ₀]
    ring
  have hdet : Y.det = 0 := by
    rw [hY, det_mul, det_mul, det_unitMatrix, mul_zero, zero_mul]
  rw [det_fin_two, h11, h01, hPQ, hRS] at hdet
  have hF : algebraMap F K (P ^ 2 - a * Q ^ 2 - b * (R ^ 2 - a * S ^ 2)) = 0 := by
    simp only [map_sub, map_mul, map_pow]
    linear_combination hdet +
      (algebraMap F K Q ^ 2 - algebraMap F K b * algebraMap F K S ^ 2) * hα
  rw [map_eq_zero_iff _ (algebraMap F K).injective] at hF
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    eq_zero_of_norm_eq_mul_norm ha hb (P := P) (Q := Q) (R := R) (S := S)
      (by linear_combination hF)
  have hY0 : Y = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hPQ, hRS, h01, h11]
  apply unitMatrix_ne_zero (K := K)
  have := congrArg (fun N => (g : Matrix (Fin 2) (Fin 2) K) * N *
    ((g⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) hY0
  simp only [mul_zero, zero_mul] at this
  rw [← this, hY]
  simp only [← mul_assoc]
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    one_mul, mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, mul_one]

end Quotient

section Existence

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]

attribute [local instance] quotientAction

/-- For a canonical extension `W`, some rigid `SL₂` cocycle has non-trivial restriction to `u`:
lift the quaternion cocycle along `H¹(u → W, μ₂ → SL₂) → H¹(Γ, SL₂/μ₂)` (Kaletha's
Proposition 3.6); a lift with trivial restriction would make the quaternion cocycle a
coboundary. -/
theorem exists_restrictCocycle_ne_one
    {inv : ProfiniteCohomology.cohomology (GaloisCohomology.unitsModule F K) 2 →
      ClassFieldTheory.Local.RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (W : UExtension F K) (hW : W.IsCanonical inv) :
    ∃ z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center, restrictCocycle W z ≠ 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : NeZero (max (Fintype.card (Fin 2)) 1) := ⟨by simp⟩
  have : Finite (center : Subgroup (SpecialLinearGroup (Fin 2) K)) :=
    Finite.of_equiv _ Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity.symm.toEquiv
  obtain ⟨b, hb⟩ := exists_not_sq_sub_mul_sq F
  have hb0 : algebraMap F K b ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap F K).injective]
    rintro rfl
    exact hb 0 0 (by ring)
  obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F K (LocalField.uniformizer F)) 2
  obtain ⟨μ, hμ'⟩ := IsSepClosed.exists_pow_nat_eq (-(algebraMap F K b)⁻¹) 2
  have hμ : μ ^ 2 * algebraMap F K b = -1 := by rw [hμ', neg_mul, inv_mul_cancel₀ hb0]
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero_iff _ (algebraMap F K).injective] at hα
    exact LocalField.uniformizer_ne_zero F hα
  set M := quatMatrix (algebraMap F K b) μ hμ
  let c : Cocycle (K ≃ₐ[F] K) (SpecialLinearGroup (Fin 2) K ⧸ center) :=
    ⟨quatCocycleFun α M, quatCocycleFun_mul hα hα0 (smul_mk_quatMatrix b μ hμ)
      (mk_quatMatrix_mul_self _ μ hμ)⟩
  let y : StableOrbit.LocallyConstantH1 (K ≃ₐ[F] K) (SpecialLinearGroup (Fin 2) K ⧸ center) :=
    ⟨Quotient.mk _ c, c, isLocallyConstant_quatCocycleFun α M, rfl⟩
  have hq : ∀ g ∈ (center : Subgroup (SpecialLinearGroup (Fin 2) K)),
      QuotientGroup.mk' center g = 1 := fun g hg =>
    (QuotientGroup.eq_one_iff g).mpr hg
  have hker : ∀ g : SpecialLinearGroup (Fin 2) K, QuotientGroup.mk' center g = 1 → g ∈ center :=
    fun g hg =>
    (QuotientGroup.eq_one_iff g).mp hg
  obtain ⟨s, ξ, hs, hps, hξ, -⟩ := id hW
  obtain ⟨x, hx⟩ := toQuotientH1_surjective W s ξ hs hps hξ
    (fun A _ _ _ hA => (classMapStatement F K inv hinv W hW s ξ hs hps hξ A hA).1)
    isLocallyConstant_smul center le_rfl smul_mem_center (QuotientGroup.mk' center)
    (QuotientGroup.mk'_surjective _) hq hker (fun σ g => rfl) y
  induction x using Quotient.inductionOn with
  | h z =>
  refine ⟨z, fun hz => ?_⟩
  have h1 := rigidH1_mk_eq_trivial_of_restrictCocycle_eq_one W sl2_hilbert90 z hz
  rw [show Quotient.mk _ z = RigidH1.mk W z from rfl, h1] at hx
  obtain ⟨g, hg⟩ := Quotient.exact hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  refine not_coboundary hα (uniformizer_not_isSquare F) hb hμ ⟨g, fun σ => ?_⟩
  have := hg σ
  change quatCocycleFun α M σ = _ * QuotientGroup.mk' center 1 * _ at this
  rw [this, map_one, mul_one]

end Existence

end Langlands.Endoscopy.Rigid.SL2
