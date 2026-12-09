import Langlands.Algebra.AdicUnitNormLifting
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.EquivFin

/-!
# Unit norms in finite rings and in complete rings with finite residue ring

Let `R` be a finite commutative ring with an involutive ring automorphism `s`, and suppose that
`τ - s(τ)` is a unit for some `τ ∈ R`. Then every `s`-fixed unit of `R` is a norm `s(w) w` of a
unit (`isUnitNormSurjective_of_finite`). Combined with the lifting theorem of
`AdicUnitNormLifting`, the same holds for a ring that is complete along an `s`-stable ideal with
finite quotient (`isUnitNormSurjective_of_isAdicComplete_of_finite`).
See `FiniteUnitNorm.md`.
-/

namespace Langlands.Algebra

section Finite

variable {R : Type*} [CommRing R]

/-- The norm `w ↦ s(w) w` on the unit group. -/
def unitNormHom (s : R ≃+* R) : Rˣ →* Rˣ :=
  Units.map (s : R →* R) * MonoidHom.id Rˣ

/-- The map `v ↦ v s(v)⁻¹` on the unit group. -/
def unitQuotientHom (s : R ≃+* R) : Rˣ →* Rˣ :=
  MonoidHom.id Rˣ / Units.map (s : R →* R)

theorem unitNormHom_val (s : R ≃+* R) (w : Rˣ) : (unitNormHom s w : R) = s w * w := rfl

theorem unitQuotientHom_mem_ker_iff (s : R ≃+* R) (v : Rˣ) :
    v ∈ (unitQuotientHom s).ker ↔ s v = v := by
  rw [MonoidHom.mem_ker]
  change v / Units.map (s : R →* R) v = 1 ↔ _
  rw [div_eq_one]
  constructor
  · intro h; exact (congrArg Units.val h).symm
  · intro h; ext; exact h.symm

/-- **Artin's element for Hilbert 90 in a finite ring.** If `τ - s(τ)` is a unit and `w` is a
unit, some `y` makes `y + w s(y)` a unit. The element `y` is chosen by the Chinese remainder
theorem, maximal ideal by maximal ideal. -/
theorem exists_isUnit_add_mul_map [Finite R] (s : R ≃+* R) (hs : ∀ x, s (s x) = x) {τ : R}
    (hτ : IsUnit (τ - s τ)) {w : R} (hw : IsUnit w) : ∃ y : R, IsUnit (y + w * s y) := by
  classical
  have : Finite (Ideal R) :=
    Finite.of_injective (fun I : Ideal R => (I : Set R)) SetLike.coe_injective
  let ι := {m : Ideal R // m.IsMaximal}
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let part : ι → ι := fun m => ⟨m.1.comap s, by have := m.2; exact Ideal.comap_isMaximal_of_equiv s⟩
  have hpart : ∀ m, part (part m) = m := fun m => by
    apply Subtype.ext
    ext x
    change s (s x) ∈ m.1 ↔ x ∈ m.1
    rw [hs]
  let c : ι → R := fun m =>
    if part m = m then (if 1 + w * s 1 ∈ m.1 then τ else 1)
    else if e m < e (part m) then 1 else 0
  have hcop : Pairwise (fun a b : ι => IsCoprime a.1 b.1) := fun a b hab => by
    have := a.2; have := b.2
    exact Ideal.isCoprime_of_isMaximal (fun h => hab (Subtype.ext h))
  obtain ⟨y, hy⟩ := Ideal.exists_forall_sub_mem_ideal hcop c
  refine ⟨y, ?_⟩
  by_contra hnu
  obtain ⟨m, hm, hym⟩ := exists_max_ideal_of_mem_nonunits hnu
  let M : ι := ⟨m, hm⟩
  have hne_top : (1 : R) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one m).2 h)
  have hunit_not_mem : ∀ {z : R}, IsUnit z → z ∉ m := fun hz h =>
    hm.ne_top (Ideal.eq_top_of_isUnit_mem m h hz)
  have hyM : y - c M ∈ m := hy M
  have hyP : s (y - c (part M)) ∈ m := hy (part M)
  by_cases hfix : part M = M
  · -- `m` is `s`-stable.
    have hcM : c M = if 1 + w * s 1 ∈ m then τ else 1 := by
      simp only [c, hfix, ↓reduceIte]; rfl
    have hsy : s (y - c M) ∈ m := by
      have h := hyP; rwa [hfix] at h
    have hdiff : (y + w * s y) - (c M + w * s (c M)) ∈ m := by
      have : (y + w * s y) - (c M + w * s (c M)) = (y - c M) + w * s (y - c M) := by
        rw [map_sub]; ring
      rw [this]; exact m.add_mem hyM (m.mul_mem_left _ hsy)
    have hcm : c M + w * s (c M) ∈ m := by
      have := m.sub_mem hym hdiff; rwa [sub_sub_cancel] at this
    by_cases h1 : 1 + w * s 1 ∈ m
    · simp only [hcM, h1, ↓reduceIte] at hcm
      have hcomb : τ * (1 + w * s 1) - (τ + w * s τ) = w * (τ - s τ) := by
        rw [map_one]; ring
      have : w * (τ - s τ) ∈ m := by
        rw [← hcomb]; exact m.sub_mem (m.mul_mem_left _ h1) hcm
      exact hunit_not_mem (hw.mul hτ) this
    · simp only [hcM, h1, ↓reduceIte] at hcm
  · -- `m` and its partner are distinct.
    have hPne : part (part M) ≠ part M := by rw [hpart]; exact Ne.symm hfix
    have heM : e M ≠ e (part M) := fun h => hfix (e.injective h).symm
    by_cases hlt : e M < e (part M)
    · have hcM : c M = 1 := by simp only [c, hfix, hlt, ↓reduceIte]
      have hcP : c (part M) = 0 := by
        have hnlt : ¬ e (part M) < e (part (part M)) := by rw [hpart]; exact lt_asymm hlt
        simp only [c, hPne, hnlt, ↓reduceIte]
      rw [hcP, sub_zero] at hyP
      rw [hcM] at hyM
      have : (1 : R) = (y + w * s y) - (y - 1) - w * s y := by ring
      exact hne_top (this ▸ m.sub_mem (m.sub_mem hym hyM) (m.mul_mem_left _ hyP))
    · have hgt : e (part M) < e M := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heM)
      have hcM : c M = 0 := by simp only [c, hfix, hlt, ↓reduceIte]
      have hcP : c (part M) = 1 := by
        have hlt' : e (part M) < e (part (part M)) := by rw [hpart]; exact hgt
        simp only [c, hPne, hlt', ↓reduceIte]
      rw [hcP] at hyP
      rw [hcM, sub_zero] at hyM
      have : w = (y + w * s y) - y - w * s (y - 1) := by rw [map_sub, map_one]; ring
      exact hunit_not_mem hw (this ▸ m.sub_mem (m.sub_mem hym hyM) (m.mul_mem_left _ hyP))

/-- **Hilbert 90 for a finite ring with an involution.** If `τ - s(τ)` is a unit, every unit
`w` with `s(w) w = 1` is `v s(v)⁻¹` for a unit `v`. -/
theorem mem_range_unitQuotientHom [Finite R] (s : R ≃+* R) (hs : ∀ x, s (s x) = x) {τ : R}
    (hτ : IsUnit (τ - s τ)) {w : Rˣ} (hw : w ∈ (unitNormHom s).ker) :
    w ∈ (unitQuotientHom s).range := by
  have hw1 : s w * w = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 hw); rwa [unitNormHom_val] at this
  obtain ⟨y, hy⟩ := exists_isUnit_add_mul_map s hs hτ w.isUnit
  refine ⟨hy.unit, ?_⟩
  have hv : (w : R) * s (y + w * s y) = y + w * s y := by
    rw [map_add, map_mul, hs, mul_add, ← mul_assoc, mul_comm (w : R) (s w), hw1, one_mul]
    ring
  change hy.unit / Units.map (s : R →* R) hy.unit = w
  rw [div_eq_iff_eq_mul]
  ext
  simp only [IsUnit.unit_spec, Units.val_mul, Units.coe_map]
  exact hv.symm

/-- **Unit norms in a finite ring.** If `R` is finite, `s` is an involutive ring automorphism
and `τ - s(τ)` is a unit for some `τ`, then every `s`-fixed unit is a norm `s(w) w`. -/
theorem isUnitNormSurjective_of_finite [Finite R] (s : R ≃+* R) (hs : ∀ x, s (s x) = x)
    {τ : R} (hτ : IsUnit (τ - s τ)) : IsUnitNormSurjective s := by
  classical
  let N := unitNormHom s
  let Q := unitQuotientHom s
  have hNQ : N.range ≤ Q.ker := by
    rintro _ ⟨w, rfl⟩
    rw [unitQuotientHom_mem_ker_iff, unitNormHom_val, map_mul, hs, mul_comm]
  have hmm : ∀ v : Rˣ, Units.map (s : R →* R) (Units.map (s : R →* R) v) = v := fun v => by
    ext; simp [hs]
  have hNm : ∀ v : Rˣ, N (Units.map (s : R →* R) v) = N v := fun v => by
    change Units.map (s : R →* R) (Units.map (s : R →* R) v) * Units.map (s : R →* R) v =
      Units.map (s : R →* R) v * v
    rw [hmm, mul_comm]
  have hQN : Q.range ≤ N.ker := by
    rintro _ ⟨v, rfl⟩
    rw [MonoidHom.mem_ker]
    change N (v / Units.map (s : R →* R) v) = 1
    rw [map_div, hNm, div_self']
  have hker : N.ker = Q.range :=
    le_antisymm (fun w hw => mem_range_unitQuotientHom s hs hτ hw) hQN
  have : Finite Rˣ := Finite.of_injective Units.val fun _ _ h => Units.ext h
  have hcard1 := Subgroup.card_ker_mul_card_range N
  have hcard2 := Subgroup.card_ker_mul_card_range Q
  rw [hker] at hcard1
  have hpos : 0 < Nat.card Q.range := Nat.card_pos
  have hcard : Nat.card N.range = Nat.card Q.ker :=
    Nat.eq_of_mul_eq_mul_left hpos (by rw [hcard1, ← hcard2, mul_comm])
  have heq : N.range = Q.ker := Subgroup.eq_of_le_of_card_ge hNQ hcard.ge
  intro u hu
  have hu' : u ∈ Q.ker := (unitQuotientHom_mem_ker_iff s u).2 hu
  rw [← heq] at hu'
  obtain ⟨w, hw⟩ := hu'
  exact ⟨w, by rw [← hw]; rfl⟩

end Finite

section Complete

variable {B : Type*} [CommRing B] (s : B ≃+* B) (I : Ideal B)

/-- An `s`-stable ideal is equal to its image when `s` is an involution. -/
theorem eq_map_of_map_mem (hs : ∀ x, s (s x) = x) (hI : ∀ x ∈ I, s x ∈ I) :
    I = I.map (s : B →+* B) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => hI x hx)
  have : s (s x) ∈ I.map (s : B →+* B) := Ideal.mem_map_of_mem _ (hI x hx)
  rwa [hs] at this

/-- The involution induced on `B ⧸ I` by an `s`-stable ideal `I`. -/
noncomputable def quotientInvolution (hs : ∀ x, s (s x) = x) (hI : ∀ x ∈ I, s x ∈ I) :
    (B ⧸ I) ≃+* (B ⧸ I) :=
  Ideal.quotientEquiv I I s (eq_map_of_map_mem s I hs hI)

theorem quotientInvolution_mk (hs : ∀ x, s (s x) = x) (hI : ∀ x ∈ I, s x ∈ I) (x : B) :
    quotientInvolution s I hs hI (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (s x) := rfl

theorem quotientInvolution_involutive (hs : ∀ x, s (s x) = x) (hI : ∀ x ∈ I, s x ∈ I)
    (x : B ⧸ I) : quotientInvolution s I hs hI (quotientInvolution s I hs hI x) = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientInvolution_mk, quotientInvolution_mk, hs]

/-- Norms of units in `B ⧸ I` lift to norms modulo `I` when `I` lies in the Jacobson
radical. -/
theorem isUnitNormSurjectiveModulo_of_quotient (hs : ∀ x, s (s x) = x)
    (hI : ∀ x ∈ I, s x ∈ I) (hJ : I ≤ (⊥ : Ideal B).jacobson)
    (hq : IsUnitNormSurjective (quotientInvolution s I hs hI)) :
    IsUnitNormSurjectiveModulo s I := by
  intro u hu
  let ub : (B ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I : B →* B ⧸ I) u
  have hub : quotientInvolution s I hs hI ub = ub := by
    change quotientInvolution s I hs hI (Ideal.Quotient.mk I u) = Ideal.Quotient.mk I u
    rw [quotientInvolution_mk, hu]
  obtain ⟨wb, hwb⟩ := hq ub hub
  obtain ⟨w₀, hw₀⟩ := Ideal.Quotient.mk_surjective (wb : B ⧸ I)
  obtain ⟨w₁, hw₁⟩ := Ideal.Quotient.mk_surjective ((wb⁻¹ : (B ⧸ I)ˣ) : B ⧸ I)
  have hmem : w₀ * w₁ - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw₀, hw₁, Units.mul_inv, map_one,
      sub_self]
  have hunit : IsUnit (w₀ * w₁) := by
    have := Ideal.mem_jacobson_bot.1 (hJ hmem) 1
    rwa [mul_one, sub_add_cancel] at this
  have hw₀u : IsUnit w₀ := isUnit_of_mul_isUnit_left hunit
  refine ⟨hw₀u.unit, ?_⟩
  rw [IsUnit.unit_spec, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
  have h1 : Ideal.Quotient.mk I (u : B) = (ub : B ⧸ I) := rfl
  have h2 : Ideal.Quotient.mk I (s w₀) = quotientInvolution s I hs hI (wb : B ⧸ I) := by
    rw [← quotientInvolution_mk, hw₀]
  rw [h1, h2, hw₀, hwb, sub_self]

/-- **Unit norms in a complete ring with finite residue ring.** Let `s` be an involutive ring
automorphism of `B`, `I` an `s`-stable ideal with `B` `I`-adically complete and `B ⧸ I` finite,
and `τ ∈ B` with `τ - s(τ)` a unit. Then every `s`-fixed unit of `B` is a norm `s(w) w` of a
unit. -/
theorem isUnitNormSurjective_of_isAdicComplete_of_finite [IsAdicComplete I B] [Finite (B ⧸ I)]
    (hs : ∀ x, s (s x) = x) (hI : ∀ x ∈ I, s x ∈ I) {τ : B} (hτ : IsUnit (τ - s τ)) :
    IsUnitNormSurjective s := by
  refine isUnitNormSurjective_of_isAdicComplete hs hI (exists_add_eq_one_of_isUnit_sub s hs hτ)
    (isUnitNormSurjectiveModulo_of_quotient s I hs hI (IsAdicComplete.le_jacobson_bot I) ?_)
  refine isUnitNormSurjective_of_finite _ (quotientInvolution_involutive s I hs hI)
    (τ := Ideal.Quotient.mk I τ) ?_
  rw [quotientInvolution_mk, ← map_sub]
  exact hτ.map _

end Complete

end Langlands.Algebra
