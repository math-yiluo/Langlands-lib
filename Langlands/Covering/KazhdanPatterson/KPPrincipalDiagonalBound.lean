import Langlands.Covering.KazhdanPatterson.KPPrincipalAdditiveCharacter

/-! # Diagonal translation of a Whittaker coefficient -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix

namespace PrincipalLayer

variable {O F E : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [Field F] [Group E]
  {r : ℕ} {u s : O}

local notation "M" => Matrix (Fin (r+1)) (Fin (r+1)) O

/-- Diagonal conjugation by the successive powers of `u` preserves the lower
triangular part of the principal subgroup. -/
theorem lower_step (ι : O →+* F) (hs : ¬ IsUnit s) (hs0 : s ≠ 0)
    (a : GeneralLinearGroup (Fin (r+1)) F)
    (ha : a.val = diagonal (fun i => ι u ^ i.val))
    (x : level r s) (hx : ∀ i j, i < j → x.val.val i j = 0) :
    ∃ y : level r s, (∀ i j, i < j → y.val.val i j = 0) ∧
      a * GeneralLinearGroup.map ι x.val * a⁻¹ = GeneralLinearGroup.map ι y.val := by
  obtain ⟨X,hX⟩ := mem_level.mp x.property
  let Y : M := Matrix.of fun i j => u ^ (i.val - j.val) * X i j
  let y : level r s := ⟨(level_unit hs Y).unit, mem_level.mpr ⟨Y,rfl⟩⟩
  have hy : y.val.val = 1 + s • Y := rfl
  have hy0 (i j) (hij : i < j) : y.val.val i j = 0 := by
    have h := hx i j hij
    simp only [hX, Matrix.add_apply, Matrix.one_apply, hij.ne, ↓reduceIte,
      zero_add, Matrix.smul_apply, smul_eq_mul] at h
    simp only [hy, Matrix.add_apply, Matrix.one_apply, hij.ne, ↓reduceIte,
      zero_add, Matrix.smul_apply, smul_eq_mul, Y, Matrix.of_apply,
      (mul_eq_zero.mp h).resolve_left hs0, mul_zero]
  refine ⟨y, hy0, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, ha, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change ι u ^ i.val * ι (x.val.val i j) = ι (y.val.val i j) * ι u ^ j.val
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [hx i j hij, hy0 i j hij, map_zero, mul_zero, zero_mul]
  · subst j
    simp [hX, hy, Y, mul_comm]
  · simp only [hX, hy, Matrix.add_apply, Matrix.one_apply, hij.ne', ↓reduceIte,
      zero_add, Matrix.smul_apply, smul_eq_mul, Y, Matrix.of_apply, map_mul, map_pow]
    have he : ι u ^ i.val = ι u ^ (i.val - j.val) * ι u ^ j.val := by
      rw [← pow_add, Nat.sub_add_cancel (show j.val ≤ i.val from hij.le)]
    rw [he]
    ring

variable (p : E →* GeneralLinearGroup (Fin (r+1)) F) (b : E)

theorem adjacent_conj (z : F) (hz : z ≠ 0)
    (hb : (p b).val = diagonal (fun i => z ^ i.val)) (g : E) (i : Fin r) (k : ℕ) :
    (p (b ^ k * g * (b ^ k)⁻¹)).val i.castSucc i.succ =
      (p g).val i.castSucc i.succ / z ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x := b ^ k * g * (b ^ k)⁻¹
    let y := b * x * b⁻¹
    have h : p y * p b = p b * p x := by simp [y, mul_assoc]
    have he := congrArg (fun A : GeneralLinearGroup (Fin (r+1)) F => A.val i.castSucc i.succ) h
    simp only [Units.val_mul, hb, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Fin.val_succ, Fin.val_castSucc, pow_succ] at he
    rw [show b ^ (k+1) * g * (b ^ (k+1))⁻¹ = y by simp [y,x,pow_succ',mul_assoc]]
    change (p x).val i.castSucc i.succ = _ at ih
    rw [ih] at he
    apply (mul_right_cancel₀ (show z ^ i.val * z ≠ 0 from mul_ne_zero (pow_ne_zero _ hz) hz))
    rw [he, pow_succ]
    field_simp

end PrincipalLayer

open PrincipalLayer

/-- The lower bound from a field Whittaker functional, given compatibility of the
local lift with one diagonal step and with the chosen upper unipotent lifts. -/
def KPPrincipalDiagonalBoundStatement : Prop :=
  ∀ (O F E : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [Field F] [Group E]
    (ι : O →+* F), Function.Injective ι → ∀ (Φ : AddChar F ℂˣ), (∀ a, Φ (ι a) = 1) →
    (∀ y : F, (∀ a, Φ (y * ι a) = 1) → ∃ d, ι d = y) →
  ∀ (r : ℕ) (u s : O), u ≠ 0 → ¬ IsUnit s →
  ∀ (p : E →* GeneralLinearGroup (Fin (r+1)) F) (b : E),
    (p b).val = diagonal (fun i => ι u ^ i.val) →
  ∀ (σ : level r s →* E), (∀ x, p (σ x) = GeneralLinearGroup.map ι x.val) →
    (∀ x y, p (b * σ x * b⁻¹) = p (σ y) → b * σ x * b⁻¹ = σ y) →
  ∀ (U : Set E), (∀ x ∈ U, b * x * b⁻¹ ∈ U) →
    (∀ x : level r s, (∀ i j, j ≤ i → x.val.val i j = (1 : Matrix _ _ O) i j) → σ x ∈ U) →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E V)
    (v : V) (ℓ : V →ₗ[ℂ] ℂ), ℓ v ≠ 0 → (∀ x, ρ (σ x) v = v) →
    (∀ g ∈ U, ∀ w, ℓ (ρ g w) = (Φ (∑ i : Fin r, (p g).val i.castSucc i.succ) : ℂ) * ℓ w) →
    (∀ w, (Compact.orbit (ρ.comp σ) w).Finite) →
  ∀ (m : ℕ), s ∣ u ^ m →
    let I := (ideal s).map (reduction (u ^ m))
    let W := fixedVectors (ρ.comp σ) ((level r ((u ^ m) ^ 2)).subgroupOf (level r s))
    ∀ [Fintype I] [FiniteDimensional ℂ W],
      Fintype.card I ^ ((r+1)*r) ≤ Module.finrank ℂ W

set_option maxHeartbeats 800000 in
theorem kpPrincipalDiagonalBound : KPPrincipalDiagonalBoundStatement := by
  intro O F E _ _ _ _ _ ι hi Φ hΦ hc r u s hu hs p b hb σ hσ he U hU hσU V _ _ ρ v ℓ hv hf hl ho m hst I W _ _
  have ht := pow_ne_zero m hu
  have hs0 : s ≠ 0 := ne_zero_of_dvd_ne_zero ht hst
  obtain ⟨ψ,hψ,_,hχ⟩ := kpPrincipalAdditiveCharacter O F ι hi Φ hΦ hc (u ^ m) ht
  let a := b ^ (m * 2)
  let τ := Subgroup.inclusion (level_le (r := r) hst)
  refine kpPrincipalWhittakerBound O r s (u ^ m) hs ht hst ψ hψ V (ρ.comp σ)
    (ρ a⁻¹ v) (ℓ.comp (ρ a)) ?_ ?_ ?_ ?_
  · simpa only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply] using hv
  · apply (ho (ρ a⁻¹ v)).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨τ x,rfl⟩
  · intro x hx
    have H (k : ℕ) : ∃ y : level r s, (∀ i j, i < j → y.val.val i j = 0) ∧
        b ^ k * σ (τ x) * (b ^ k)⁻¹ = σ y := by
      induction k with
      | zero => exact ⟨τ x,hx,by simp⟩
      | succ k ih =>
        obtain ⟨z,hz,hk⟩ := ih
        obtain ⟨y,hy,hy'⟩ := lower_step ι hs hs0 (p b) hb z hz
        refine ⟨y,hy,?_⟩
        rw [show b ^ (k+1) * σ (τ x) * (b ^ (k+1))⁻¹ = b * σ z * b⁻¹ by
          rw [← hk]; simp [pow_succ', mul_assoc]]
        exact he z y (by rw [map_mul,map_mul,map_inv,hσ,hσ,hy'])
    obtain ⟨y,_,hy⟩ := H (m * 2)
    change a * σ (τ x) * a⁻¹ = σ y at hy
    change ρ (σ (τ x)) (ρ a⁻¹ v) = ρ a⁻¹ v
    rw [← Module.End.mul_apply, ← map_mul, show σ (τ x) * a⁻¹ = a⁻¹ * σ y by
      rw [← hy]; simp [mul_assoc], map_mul, Module.End.mul_apply, hf]
  · intro x hx w
    have H (k : ℕ) : b ^ k * σ (τ x) * (b ^ k)⁻¹ ∈ U := by
      induction k with
      | zero => simpa using hσU (τ x) hx
      | succ k ih => simpa only [pow_succ', _root_.mul_inv_rev, mul_assoc] using hU _ ih
    change ℓ (ρ a (ρ (σ (τ x)) w)) = _ * ℓ (ρ a w)
    have heq := hl _ (H (m * 2)) (ρ a w)
    change ℓ (ρ (a * σ (τ x) * a⁻¹) (ρ a w)) = _ at heq
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at heq
    rw [← Module.End.mul_apply, ← map_mul, heq, hχ]
    have hz := (map_ne_zero_iff ι hi).mpr hu
    simp only [adjacent_conj p b _ hz hb, hσ, map_pow, pow_mul (ι u)]
    rfl

end Langlands.KazhdanPatterson
