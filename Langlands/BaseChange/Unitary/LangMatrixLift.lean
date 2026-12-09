import Langlands.BaseChange.Unitary.LangMatrixResidue
import Mathlib.RingTheory.AdicCompletion.Basic

/-! # Lifting matrix Lang equations over a complete local ring -/

noncomputable section

universe u

open IsLocalRing Matrix
open Langlands.GroupTheory Langlands.UnitaryDiscriminant
open scoped SModEq

namespace Langlands.BaseChange.Unitary

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {n : Type} [Fintype n] [DecidableEq n]

local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "res" => residue R
local notation "M" => Matrix n n R

private def matrixCongr (r : ℕ) (X Y : M) : Prop :=
  (Ideal.Quotient.mk (𝔪 ^ r)).mapMatrix X = (Ideal.Quotient.mk (𝔪 ^ r)).mapMatrix Y

private theorem matrixCongr_iff_entries {r : ℕ} {X Y : M} :
    matrixCongr r X Y ↔ ∀ i j, X i j - Y i j ∈ 𝔪 ^ r := by
  exact Matrix.ext_iff.symm.trans
    (forall₂_congr fun i j => Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := 𝔪 ^ r) (X i j) (Y i j))

private theorem matrixCongr_mono {r s : ℕ} (hrs : r ≤ s) {X Y : M}
    (h : matrixCongr s X Y) : matrixCongr r X Y := by
  rw [matrixCongr_iff_entries] at h ⊢
  exact fun i j => Ideal.pow_le_pow_right hrs (h i j)

private theorem matrixCongr_one {X Y : M} :
    matrixCongr 1 X Y ↔ (res).mapMatrix X = (res).mapMatrix Y := by
  rw [matrixCongr_iff_entries, pow_one, ← Matrix.ext_iff]
  exact forall₂_congr (fun i j => (Ideal.Quotient.mk_eq_mk_iff_sub_mem
    (I := 𝔪) (X i j) (Y i j)).symm)

private theorem matrixCongr_iff_smul {π : R} (hπ : 𝔪 = Ideal.span {π})
    {r : ℕ} {X Y : M} : matrixCongr r X Y ↔ ∃ Z : M, X - Y = π ^ r • Z := by
  rw [matrixCongr_iff_entries, hπ, Ideal.span_singleton_pow]
  constructor
  · intro h
    choose z hz using fun i j => Ideal.mem_span_singleton.mp (h i j)
    exact ⟨Matrix.of z, Matrix.ext hz⟩
  · rintro ⟨Z, hZ⟩ i j
    exact Ideal.mem_span_singleton.mpr ⟨Z i j, congrFun (congrFun hZ i) j⟩

private theorem residue_unit_iff (X : M) : IsUnit ((res).mapMatrix X) ↔ IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact ⟨isUnit_of_map_unit res _, fun h => h.map res⟩

private theorem exists_matrix_residue_lift (Z : Matrix n n κ) :
    ∃ X : M, (res).mapMatrix X = Z := by
  choose x hx using fun i j => residue_surjective (R := R) (Z i j)
  exact ⟨Matrix.of x, Matrix.ext hx⟩

omit [IsLocalRing R] in
private theorem mapMatrix_smul_ring {S : Type*} [CommRing S] (f : R →+* S) (a : R) (X : M) :
    f.mapMatrix (a • X) = f a • f.mapMatrix X := by
  ext i j
  change f (a * X i j) = f a * f (X i j)
  exact map_mul f _ _

private theorem matrixCongr_mapMatrix {π : R} (hπ : 𝔪 = Ideal.span {π}) (f : R →+* R)
    (hf : f π = π) {r : ℕ} {X Y : M} (h : matrixCongr r X Y) :
    matrixCongr r (f.mapMatrix X) (f.mapMatrix Y) := by
  rw [matrixCongr_iff_smul hπ] at h ⊢
  obtain ⟨Z, hZ⟩ := h
  exact ⟨f.mapMatrix Z, by rw [← map_sub, hZ, mapMatrix_smul_ring, map_pow, hf]⟩

private theorem matrixCongr_transpose {r : ℕ} {X Y : M} (h : matrixCongr r X Y) :
    matrixCongr r Xᵀ Yᵀ := by
  rw [matrixCongr_iff_entries] at h ⊢
  exact fun i j => h j i

private theorem exists_matrix_eq_zero_of_step [IsAdicComplete 𝔪 R] (f : M → M)
    (hf : ∀ r X Y, matrixCongr r X Y → matrixCongr r (f X) (f Y))
    (hstart : ∃ X, IsUnit X ∧ matrixCongr 1 (f X) 0)
    (hstep : ∀ r X, IsUnit X → matrixCongr (r + 1) (f X) 0 →
      ∃ Y, matrixCongr (r + 1) X Y ∧ matrixCongr (r + 2) (f Y) 0) :
    ∃ X, IsUnit X ∧ f X = 0 := by
  let admissible (r : ℕ) := {X // IsUnit X ∧ matrixCongr (r + 1) (f X) 0}
  let step (r : ℕ) (X : admissible r) : M := (hstep r X X.2.1 X.2.2).choose
  have hstep' (r : ℕ) (X : admissible r) :
      matrixCongr (r + 1) X (step r X) ∧ matrixCongr (r + 2) (f (step r X)) 0 :=
    (hstep r X X.2.1 X.2.2).choose_spec
  let seq : ∀ r, admissible r := Nat.rec ⟨hstart.choose, hstart.choose_spec⟩ fun r X =>
    ⟨step r X, (residue_unit_iff _).1 (by
      rw [← matrixCongr_one.mp (matrixCongr_mono (Nat.le_add_left 1 r) (hstep' r X).1)]
      exact (residue_unit_iff _).2 X.2.1), (hstep' r X).2⟩
  have hsucc (r : ℕ) : matrixCongr (r + 1) (seq r).1 (seq (r + 1)).1 := hstep' r (seq r) |>.1
  have hcauchy (r s : ℕ) (hrs : r ≤ s) : matrixCongr r (seq r).1 (seq s).1 := by
    induction s, hrs using Nat.le_induction with
    | base => rfl
    | succ s hrs ih => exact ih.trans (matrixCongr_mono (hrs.trans (Nat.le_succ s)) (hsucc s))
  have hex (i j : n) : ∃ y : R, ∀ r, (seq r).1 i j - y ∈ 𝔪 ^ r := by
    have hc {r s : ℕ} (hrs : r ≤ s) :
        (seq r).1 i j ≡ (seq s).1 i j [SMOD (𝔪 ^ r • ⊤ : Submodule R R)] := by
      simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using
        matrixCongr_iff_entries.mp (hcauchy r s hrs) i j
    obtain ⟨y, hy⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete 𝔪 R) hc
    refine ⟨y, fun r => ?_⟩
    simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hy r
  choose y hy using hex
  let Y : M := Matrix.of y
  have hY (r : ℕ) : matrixCongr r (seq r).1 Y := matrixCongr_iff_entries.mpr fun i j => hy i j r
  refine ⟨Y, (residue_unit_iff _).1 ?_, ?_⟩
  · rw [← matrixCongr_one.mp (hY 1)]
    exact (residue_unit_iff _).2 (seq 1).2.1
  · ext i j
    rw [IsHausdorff.eq_iff_smodEq (I := 𝔪)]
    intro r
    have h : matrixCongr r (f Y) 0 := (hf r _ _ (hY r)).symm.trans
      (matrixCongr_mono (Nat.le_succ r) (seq r).2.2)
    simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using
      matrixCongr_iff_entries.mp h i j

private def matrixRightMul {K : Type*} [CommRing K] (a : GL n K) :
    Matrix n n K ≃ₗ[K] Matrix n n K where
  __ := LinearMap.mulRight K a.val
  invFun X := X * a.inv
  left_inv X := by
    change (X * a.val) * a.inv = X
    rw [mul_assoc, a.val_inv, mul_one]
  right_inv X := by
    change (X * a.inv) * a.val = X
    rw [mul_assoc, a.inv_val, mul_one]

private def matrixLeftMul {K : Type*} [CommRing K] (a : GL n K) :
    Matrix n n K ≃ₗ[K] Matrix n n K where
  __ := LinearMap.mulLeft K a.val
  invFun X := a.inv * X
  left_inv X := by
    change a.inv * (a.val * X) = X
    rw [← mul_assoc, a.inv_val, one_mul]
  right_inv X := by
    change a.val * (a.inv * X) = X
    rw [← mul_assoc, a.val_inv, one_mul]

private theorem matrixCongr_smul_succ {π : R} (hπ : 𝔪 = Ideal.span {π}) (r : ℕ)
    {X : M} (hX : (res).mapMatrix X = 0) : matrixCongr (r + 1) (π ^ r • X) 0 := by
  have h : matrixCongr 1 X 0 := matrixCongr_one.mpr (by simpa using hX)
  obtain ⟨Z, hZ⟩ := (matrixCongr_iff_smul hπ).mp h
  rw [matrixCongr_iff_smul hπ]
  refine ⟨Z, ?_⟩
  rw [sub_zero, pow_one] at hZ
  rw [sub_zero, hZ, smul_smul, pow_succ]

private theorem matrixCongr_add_smul {π : R} (hπ : 𝔪 = Ideal.span {π}) (r : ℕ) (X Y : M) :
    matrixCongr r X (X + π ^ r • Y) := by
  rw [matrixCongr_iff_smul hπ]
  exact ⟨-Y, by simp⟩

section Frobenius

variable (p : ℕ) [ExpChar (ResidueField R) p] (e : ℕ) (he : 2 ≤ p ^ e)
variable {π : R} (hπ : maximalIdeal R = Ideal.span {π}) (φ : R →+* R) (hφ : φ π = π)
variable (hres : (residue R).comp φ = (langPowerMap (ResidueField R) p e
  (ResidueField R)).comp (residue R))

local notation "powMatrix" => RingHom.mapMatrix (langPowerMap (ResidueField R) p e (ResidueField R))
local notation "Φ" => RingHom.mapMatrix φ
local notation "red" => RingHom.mapMatrix (residue R)

include hres in
private theorem residue_mapMatrix (X : M) : red (Φ X) = powMatrix (red X) := by
  ext i j
  exact RingHom.congr_fun hres (X i j)

variable [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]

include he hπ hφ hres

/-- Split matrix Lang surjectivity over an adically complete local ring
for an endomorphism fixing a generator of the maximal ideal and inducing
a positive characteristic power on its algebraically closed residue field. -/
theorem langSurjective_lift_gl :
    LangSurjective (GeneralLinearGroup.map φ : GL n R →* GL n R) := by
  intro a
  let a₀ := GeneralLinearGroup.map (res) a
  let error : M → M := fun X => Φ X - X * a.val
  have hcont {r : ℕ} {X Y : M} (h : matrixCongr r X Y) :
      matrixCongr r (error X) (error Y) := by
    have h' := matrixCongr_mapMatrix hπ φ hφ h
    unfold matrixCongr at h h' ⊢
    dsimp [error]
    rw [map_sub, map_sub, map_mul, map_mul, h, h']
  have hstart : ∃ X, IsUnit X ∧ matrixCongr 1 (error X) 0 := by
    obtain ⟨b, hb⟩ := langSurjective_langPowerGL κ p n e he a₀
    obtain ⟨X, hX⟩ := exists_matrix_residue_lift b.val
    refine ⟨X, (residue_unit_iff X).1 ?_, ?_⟩
    · rw [hX]
      exact b.isUnit
    · rw [matrixCongr_one, map_zero]
      change red (Φ X - X * a.val) = 0
      rw [map_sub, map_mul, residue_mapMatrix p e φ hres, hX, sub_eq_zero]
      exact congrArg Units.val (inv_mul_eq_iff_eq_mul.mp hb)
  have hstep (r : ℕ) (X : M) (_hX : IsUnit X) (h : matrixCongr (r + 1) (error X) 0) :
      ∃ Y, matrixCongr (r + 1) X Y ∧ matrixCongr (r + 2) (error Y) 0 := by
    obtain ⟨D, hD⟩ := (matrixCongr_iff_smul hπ).mp h
    rw [sub_zero] at hD
    let neg : Matrix n n κ ≃ₗ[κ] Matrix n n κ := LinearEquiv.neg κ
    obtain ⟨Z₀, hZ₀⟩ := exists_matrix_langPower_add κ p n e he (LinearEquiv.refl _ _)
      ((matrixRightMul a₀).trans neg) (-red D)
    change powMatrix Z₀ + -(Z₀ * a₀.val) = -red D at hZ₀
    obtain ⟨Z, hZ⟩ := exists_matrix_residue_lift Z₀
    refine ⟨X + π ^ (r + 1) • Z, matrixCongr_add_smul hπ _ X Z, ?_⟩
    have hE : error (X + π ^ (r + 1) • Z) =
        π ^ (r + 1) • (D + (Φ Z - Z * a.val)) := calc
      _ = error X + π ^ (r + 1) • (Φ Z - Z * a.val) := by
        simp only [error, map_add, mapMatrix_smul_ring, map_pow, hφ, add_mul, smul_mul, smul_sub]
        abel
      _ = _ := by rw [hD, smul_add]
    rw [hE]
    apply matrixCongr_smul_succ hπ
    rw [map_add, map_sub, map_mul, residue_mapMatrix p e φ hres, hZ]
    change red D + (powMatrix Z₀ - Z₀ * a₀.val) = 0
    rw [sub_eq_add_neg, hZ₀, add_neg_cancel]
  obtain ⟨X, hX, hEq⟩ := exists_matrix_eq_zero_of_step error (fun _ _ _ => hcont) hstart hstep
  refine ⟨hX.unit, inv_mul_eq_iff_eq_mul.mpr ?_⟩
  apply Units.ext
  change Φ hX.unit.val = hX.unit.val * a.val
  rw [hX.unit_spec]
  exact sub_eq_zero.mp hEq

/-- The inverse-transpose matrix Lang equation over an adically complete local ring
with algebraically closed residue field. -/
theorem langSurjective_lift_invTranspose_gl :
    LangSurjective (invTranspose.comp (GeneralLinearGroup.map φ) : GL n R →* GL n R) := by
  intro a
  let a₀ := GeneralLinearGroup.map (res) a
  let error : M → M := fun X => (Φ X)ᵀ * X - (a⁻¹).val
  have hcont {r : ℕ} {X Y : M} (h : matrixCongr r X Y) :
      matrixCongr r (error X) (error Y) := by
    have h' := matrixCongr_transpose (matrixCongr_mapMatrix hπ φ hφ h)
    unfold matrixCongr at h h' ⊢
    dsimp [error]
    rw [map_sub, map_sub, map_mul, map_mul, h, h']
  have hstart : ∃ X, IsUnit X ∧ matrixCongr 1 (error X) 0 := by
    obtain ⟨b, hb⟩ := langSurjective_invTranspose_langPowerGL κ p n e he a₀
    obtain ⟨X, hX⟩ := exists_matrix_residue_lift b.val
    refine ⟨X, (residue_unit_iff X).1 (hX.symm ▸ b.isUnit), ?_⟩
    have hi := congrArg (fun g : GL n κ => g⁻¹) hb
    rw [_root_.mul_inv_rev, inv_inv] at hi
    rw [matrixCongr_one, map_zero]
    change red ((Φ X)ᵀ * X - (a⁻¹).val) = 0
    rw [map_sub, map_mul, sub_eq_zero]
    change (red (Φ X))ᵀ * red X = (GeneralLinearGroup.map (res) a⁻¹).val
    rw [residue_mapMatrix p e φ hres, hX, map_inv]
    exact congrArg Units.val hi
  have hstep (r : ℕ) (X : M) (hX : IsUnit X) (h : matrixCongr (r + 1) (error X) 0) :
      ∃ Y, matrixCongr (r + 1) X Y ∧ matrixCongr (r + 2) (error Y) 0 := by
    obtain ⟨D, hD⟩ := (matrixCongr_iff_smul hπ).mp h
    rw [sub_zero] at hD
    let X₀ := GeneralLinearGroup.map (res) hX.unit
    let TX₀ := (invTranspose (langPowerGL κ p n e κ X₀))⁻¹
    have hX₀ : X₀.val = red X := by change red hX.unit.val = _; rw [hX.unit_spec]
    have hTX₀ : TX₀.val = (red (Φ X))ᵀ := by
      change (powMatrix X₀.val)ᵀ = _
      rw [hX₀, residue_mapMatrix p e φ hres]
    obtain ⟨Z₀, hZ₀⟩ := exists_matrix_langPower_add κ p n e he
      ((Matrix.transposeLinearEquiv n n κ κ).trans (matrixRightMul X₀))
      (matrixLeftMul TX₀) (-red D)
    change (powMatrix Z₀)ᵀ * X₀.val + TX₀.val * Z₀ = -red D at hZ₀
    obtain ⟨Z, hZ⟩ := exists_matrix_residue_lift Z₀
    let s := π ^ (r + 1)
    refine ⟨X + s • Z, matrixCongr_add_smul hπ _ X Z, ?_⟩
    have hE : error (X + s • Z) =
        s • (D + ((Φ Z)ᵀ * X + (Φ X)ᵀ * Z) + s • ((Φ Z)ᵀ * Z)) := calc
      _ = error X + s • ((Φ Z)ᵀ * X + (Φ X)ᵀ * Z) + s • (s • ((Φ Z)ᵀ * Z)) := by
        have hs : φ s = s := by dsimp [s]; rw [map_pow, hφ]
        simp only [error, map_add, mapMatrix_smul_ring, hs, transpose_add, transpose_smul,
          add_mul, mul_add, smul_mul, Matrix.mul_smul, smul_add]
        abel
      _ = _ := by rw [hD]; simp only [s, smul_add, add_assoc]
    rw [hE]
    apply matrixCongr_smul_succ hπ
    have hπ₀ : (res) π = 0 := (residue_eq_zero_iff π).mpr (by
      rw [hπ]
      exact Ideal.mem_span_singleton_self π)
    have hs₀ : (res) s = 0 := by simp [s, hπ₀]
    have hT : red ((Φ Z)ᵀ) = (powMatrix Z₀)ᵀ := by
      change (red (Φ Z))ᵀ = _
      rw [residue_mapMatrix p e φ hres, hZ]
    rw [map_add, map_add, map_add, map_mul, map_mul, mapMatrix_smul_ring, hs₀, zero_smul,
      add_zero, hT, hZ]
    change red D + ((powMatrix Z₀)ᵀ * red X + (red (Φ X))ᵀ * Z₀) = 0
    rw [← hX₀, ← hTX₀, hZ₀, add_neg_cancel]
  obtain ⟨X, hX, hEq⟩ := exists_matrix_eq_zero_of_step error (fun _ _ _ => hcont) hstart hstep
  let b := hX.unit
  have hb : (invTranspose (GeneralLinearGroup.map φ b))⁻¹ * b = a⁻¹ := by
    apply Units.ext
    change (Φ b.val)ᵀ * b.val = (a⁻¹).val
    change (Φ hX.unit.val)ᵀ * hX.unit.val = (a⁻¹).val
    rw [hX.unit_spec]
    exact sub_eq_zero.mp hEq
  refine ⟨b, ?_⟩
  have hi := congrArg (fun g : GL n R => g⁻¹) hb
  simpa only [_root_.mul_inv_rev, inv_inv, MonoidHom.comp_apply] using hi

end Frobenius

end Langlands.BaseChange.Unitary
