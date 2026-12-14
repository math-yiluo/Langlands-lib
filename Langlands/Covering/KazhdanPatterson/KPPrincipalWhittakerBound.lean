import Langlands.Covering.KazhdanPatterson.KPPrincipalOrbitBound
import Langlands.Representation.Jacquet.CharacterAveraging
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # Whittaker averaging and growth of congruence fixed spaces -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix

namespace PrincipalLayer

variable {O : Type} [CommRing O] {r : ℕ} {t : O}

local notation "M" => Matrix (Fin (r+1)) (Fin (r+1)) O

/-- A left upper unitriangular operation at the same level makes `x` lower triangular. -/
theorem clear [IsLocalRing O] (ht : ¬ IsUnit t) (x : level r t) :
    ∃ u : level r t, (∀ i j, j ≤ i → u.val.val i j = (1 : M) i j) ∧
      (∀ i j, i < j → (u * x).val.val i j = 0) := by
  obtain ⟨X,hX⟩ := mem_level.mp x.property
  let Y : Fin (r+1) → M := fun i => Matrix.of fun k j => if i < j then X k j else 0
  let B : Fin (r+1) → level r t := fun i =>
    ⟨(level_unit ht (Y i)).unit, mem_level.mpr ⟨Y i,rfl⟩⟩
  have he (i j k : Fin (r+1)) : (B i).val.val k j =
      if i < j then x.val.val k j else (1 : M) k j := by
    change (1 + t • Y i) k j = _
    rw [hX]
    by_cases h : i < j <;> simp [Y, h]
  choose Z hZ using fun i => mem_level.mp ((B i)⁻¹).property
  let A : M := Matrix.of fun i j => Z i i j
  let u : level r t := ⟨(level_unit ht A).unit, mem_level.mpr ⟨A,rfl⟩⟩
  have hu (i k) : u.val.val i k = (B i).val.inv i k := by
    change (1 + t • A) i k = ((B i)⁻¹).val.val i k
    rw [hZ]
    rfl
  have hrow (i j) : (∑ k, u.val.val i k * (B i).val.val k j) = (1 : M) i j := by
    simp_rw [hu]
    rw [← Matrix.mul_apply, Units.inv_val]
  refine ⟨u, ?_, ?_⟩
  · intro i j h
    simpa [he, not_lt.mpr h, Matrix.one_apply] using hrow i j
  · intro i j h
    change (u.val.val * x.val.val) i j = 0
    simpa [Matrix.mul_apply, he, h, Matrix.one_apply, h.ne] using hrow i j

theorem symbol_mul [IsDomain O] (ht : t ≠ 0) (x y : level r t) :
    symbol t (x * y) = symbol t x + symbol t y := by
  obtain ⟨X,hX⟩ := mem_level.mp x.property
  obtain ⟨Y,hY⟩ := mem_level.mp y.property
  have h : (x * y).val.val = 1 + t • (X + Y + t • (X * Y)) := by
    change x.val.val * y.val.val = _
    rw [hX, hY, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_add]
    abel
  rw [symbol_eq ht _ _ h, symbol_eq ht x X hX, symbol_eq ht y Y hY,
    map_add, reduce_smul, add_zero, map_add]

theorem trace_shift (A : M) : trace (A * kpWhittakerShift r O) =
    ∑ i : Fin r, A i.castSucc i.succ := by
  rw [Matrix.trace, Fin.sum_univ_castSucc]
  have hz : (A * kpWhittakerShift r O) (Fin.last r) (Fin.last r) = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by simp [kpWhittakerShift, k.isLt.ne]
  simp [Matrix.diag_apply, hz, WhittakerOrbit.shift_column]

variable [IsDomain O]

/-- Character obtained by applying `ψ` to the first superdiagonal sum of the symbol. -/
def whittaker (r : ℕ) (ht : t ≠ 0) (ψ : AddChar (O ⧸ ideal t) ℂˣ) : level r t →* ℂˣ where
  toFun x := ψ (trace (symbol t x * kpWhittakerShift r _))
  map_one' := by rw [symbol_zero ht _ (Subgroup.one_mem _), zero_mul, Matrix.trace_zero,
      AddChar.map_zero_eq_one]
  map_mul' x y := by rw [symbol_mul ht, add_mul, Matrix.trace_add, AddChar.map_add_eq_mul]

theorem whittaker_lower (ht : t ≠ 0) (ψ : AddChar (O ⧸ ideal t) ℂˣ) (x : level r t)
    (hx : ∀ i j, i < j → x.val.val i j = 0) : whittaker r ht ψ x = 1 := by
  obtain ⟨X,hX⟩ := mem_level.mp x.property
  change ψ (trace _) = 1
  rw [symbol_eq ht x X hX, trace_shift, Finset.sum_eq_zero, AddChar.map_zero_eq_one]
  intro i _
  have h := hx i.castSucc i.succ (by simp)
  simp only [hX, Matrix.add_apply, Matrix.one_apply, (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne), ↓reduceIte,
    zero_add, Matrix.smul_apply, smul_eq_mul] at h
  simp [RingHom.mapMatrix_apply, (mul_eq_zero.mp h).resolve_left ht]

private theorem average {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (χ : G →* ℂˣ) (ℓ : V →ₗ[ℂ] ℂ) (v : V)
    (ho : (Compact.orbit ρ v).Finite) (hv : ℓ v ≠ 0)
    (h : ∀ x, ℓ (ρ x v) = (χ x : ℂ) * ℓ v) :
    ∃ w : V, w ≠ 0 ∧ ∀ x, ρ x w = (χ x : ℂ) • w := by
  let τ := twist χ⁻¹ ρ
  have ht (x : G) (w : V) : τ x w = (χ x : ℂ)⁻¹ • ρ x w := by
    change ((χ⁻¹ x : ℂˣ) : ℂ) • ρ x w = _
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  have hf : (Compact.orbit τ v).Finite := by
    refine (ho.image (fun w => (ℓ w / ℓ v)⁻¹ • w)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨ρ x v, ⟨x,rfl⟩, by dsimp only; rw [ht, h, mul_div_cancel_right₀ _ hv]⟩
  let := hf.to_subtype
  have he := Jacquet.Localization.apply_orbitMean τ v ℓ (fun x => by
    rw [ht, map_smul, h, smul_eq_mul, inv_mul_cancel_left₀ (Units.ne_zero _)])
  refine ⟨Compact.orbitMean τ v, fun e => hv (by rw [← he,e,map_zero]), fun x => ?_⟩
  have hx := Compact.orbitMean_invariant τ v x
  rw [ht] at hx
  exact (inv_smul_eq_iff₀ (Units.ne_zero _)).mp hx

end PrincipalLayer

open PrincipalLayer

/-- A Whittaker coefficient on the upper part of a principal subgroup gives the
regular nilpotent lower bound at the squared level. -/
def KPPrincipalWhittakerBoundStatement : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (r : ℕ) (s t : O),
    ¬ IsUnit s → ∀ (ht : t ≠ 0) (hst : s ∣ t),
  let I := (ideal s).map (reduction t)
  ∀ [Fintype I] (ψ : AddChar (O ⧸ ideal t) ℂˣ), ψ.IsPrimitive →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (level r s) V),
    let W := fixedVectors ρ ((level r (t ^ 2)).subgroupOf (level r s))
    let τ := ρ.comp (Subgroup.inclusion (level_le (r := r) hst))
    ∀ [FiniteDimensional ℂ W] (v : V) (ℓ : V →ₗ[ℂ] ℂ), ℓ v ≠ 0 →
      (Compact.orbit τ v).Finite →
      (∀ x : level r t, (∀ i j, i < j → x.val.val i j = 0) → τ x v = v) →
      (∀ x : level r t, (∀ i j, j ≤ i → x.val.val i j = (1 : Matrix _ _ O) i j) →
        ∀ w, ℓ (τ x w) = (whittaker r ht ψ x : ℂ) * ℓ w) →
      Fintype.card I ^ ((r+1)*r) ≤ Module.finrank ℂ W

set_option maxHeartbeats 800000 in
theorem kpPrincipalWhittakerBound : KPPrincipalWhittakerBoundStatement := by
  intro O _ _ _ r s t hs ht hst I _ ψ hψ V _ _ ρ W τ _ v ℓ hv ho hl hu
  have hnt : ¬ IsUnit t := fun h => hs (isUnit_of_dvd_unit hst h)
  have hm (x : level r t) : ℓ (τ x v) = (whittaker r ht ψ x : ℂ) * ℓ v := by
    obtain ⟨u,h1,h2⟩ := PrincipalLayer.clear hnt x
    have he := hl _ h2
    rw [map_mul, Module.End.mul_apply] at he
    have hχ := whittaker_lower ht ψ _ h2
    rw [map_mul] at hχ
    apply mul_left_cancel₀ (Units.ne_zero (whittaker r ht ψ u))
    rw [← hu u h1, he, ← mul_assoc, ← Units.val_mul, hχ, Units.val_one, one_mul]
  obtain ⟨w,hw,he⟩ := PrincipalLayer.average τ (whittaker r ht ψ) ℓ v ho hv hm
  refine kpPrincipalOrbitBound O r s t hs ht hst (fun a => (ψ a : ℂ)) (by simp) ?_ V ρ w hw
    (fun x _ => he x)
  intro a b h
  apply AddChar.to_mulShift_inj_of_isPrimitive hψ
  ext z
  simpa [AddChar.mulShift_apply, mul_comm] using h z

end Langlands.KazhdanPatterson
