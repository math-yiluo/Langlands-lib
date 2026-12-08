import Langlands.Global.Arithmetic.IdeleSUnits

/-!
# Finiteness of power Selmer groups of a number field

For a number field `K`, `n ≠ 0` and a finite set `S` of finite places, the elements `a ∈ Kˣ`
whose valuation at every finite place outside `S` is divisible by `n` have finite image in
`Kˣ / (Kˣ)ⁿ`. For tuples, the elements `t ∈ (Kˣ)ʳ` with `n ∣ v(tᵢ) - v(tⱼ)` and `n ∣ m v(tᵢ)` at
every finite place `v ∉ S` have finite image modulo the subgroup of tuples `δ sⁿ` with `δᵐ` an
`n`-th power.
-/

noncomputable section

namespace Langlands.Global.Arithmetic.IdeleSUnits

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global.Arithmetic.SUnitIndex
open scoped NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The exponent `Kˣ → ℤ` (multiplicatively) of an element at a finite place `v`: the exponent of
its principal idele. -/
def unitExponent (v : HeightOneSpectrum (𝓞 K)) : Kˣ →* Multiplicative ℤ :=
  (ideleExponent v).comp (IdeleGroup.unitEmbedding (𝓞 K) K)

variable {K}

theorem unitExponent_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    unitExponent K v a = 1 ↔ v.valuation K (a : K) = 1 :=
  ideleExponent_unitEmbedding_eq_one_iff v a

theorem mem_sUnits_iff_unitExponent {S : Finset (HeightOneSpectrum (𝓞 K))} (a : Kˣ) :
    a ∈ sUnits K S ↔ ∀ v ∉ S, unitExponent K v a = 1 := by
  rw [← unitEmbedding_mem_sUnitIdeles_iff, mem_sUnitIdeles_iff]
  rfl

/-- An element of `Kˣ` has exponent zero at all but finitely many finite places. -/
theorem finite_setOf_unitExponent_ne_one (a : Kˣ) :
    {v : HeightOneSpectrum (𝓞 K) | unitExponent K v a ≠ 1}.Finite := by
  refine ((Support.finite (𝓞 K) (a : K)).union (Support.finite (𝓞 K) ((a⁻¹ : Kˣ) : K))).subset
    fun v hv => ?_
  simp only [Set.mem_ofPred_eq, ne_eq, unitExponent_eq_one_iff] at hv
  have h0 : v.valuation K (a : K) ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact a.ne_zero
  rcases lt_or_gt_of_ne hv with h | h
  · right
    change 1 < v.valuation K ((a⁻¹ : Kˣ) : K)
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
  · exact Or.inl h

variable (K) in
/-- The power Selmer group: the elements of `Kˣ` whose exponent at every finite place outside
`S` is divisible by `n`. -/
def powerSelmer (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup Kˣ :=
  ⨅ (v) (_ : v ∉ S), (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range.comap
    (unitExponent K v)

theorem mem_powerSelmer_iff {n : ℕ} {S : Finset (HeightOneSpectrum (𝓞 K))} {a : Kˣ} :
    a ∈ powerSelmer K n S ↔ ∀ v ∉ S, ∃ y : Multiplicative ℤ, y ^ n = unitExponent K v a := by
  simp only [powerSelmer, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.mem_range,
    powMonoidHom_apply]

/-- With global uniformizers outside `S'`, every element of the power Selmer group of `S ⊆ S'`
is an `S'`-unit times an `n`-th power. -/
theorem exists_sUnit_mul_pow_of_mem_powerSelmer {n : ℕ} {S S' : Finset (HeightOneSpectrum (𝓞 K))}
    (hSS' : S ⊆ S') (hS' : HasGlobalUniformizers K S') {a : Kˣ} (ha : a ∈ powerSelmer K n S) :
    ∃ u ∈ sUnits K S', ∃ b : Kˣ, a = u * b ^ n := by
  classical
  rw [mem_powerSelmer_iff] at ha
  have hfin := finite_setOf_unitExponent_ne_one a
  let T : Finset (HeightOneSpectrum (𝓞 K)) := hfin.toFinset.filter (· ∉ S')
  have hT (v : HeightOneSpectrum (𝓞 K)) : v ∈ T ↔ unitExponent K v a ≠ 1 ∧ v ∉ S' := by
    simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hy (v : HeightOneSpectrum (𝓞 K)) : ∃ y : Multiplicative ℤ, v ∉ S' →
      y ^ n = unitExponent K v a := by
    by_cases hv : v ∈ S'
    · exact ⟨1, fun h => absurd hv h⟩
    · obtain ⟨y, hy⟩ := ha v (fun h => hv (hSS' h))
      exact ⟨y, fun _ => hy⟩
  choose y hy using hy
  have hπ (v : HeightOneSpectrum (𝓞 K)) : ∃ π : Kˣ, v ∉ S' →
      Multiplicative.toAdd (unitExponent K v π) = -1 ∧
        ∀ w ∉ S', w ≠ v → unitExponent K w π = 1 := by
    by_cases hv : v ∈ S'
    · exact ⟨1, fun h => absurd hv h⟩
    · obtain ⟨π, h1, h2⟩ := hS' v hv
      exact ⟨π, fun _ => ⟨h1, h2⟩⟩
  choose π hπ using hπ
  let b : Kˣ := ∏ v ∈ T, π v ^ Multiplicative.toAdd (y v)
  refine ⟨a * b ^ n, ?_, b⁻¹, by group⟩
  rw [mem_sUnits_iff_unitExponent]
  intro w hw
  have hother (v : HeightOneSpectrum (𝓞 K)) (hvT : v ∈ T) (hvw : v ≠ w) :
      unitExponent K w (π v ^ Multiplicative.toAdd (y v)) = 1 := by
    rw [map_zpow, (hπ v ((hT v).mp hvT).2).2 w hw (Ne.symm hvw), one_zpow]
  rw [map_mul, map_pow]
  by_cases hwT : w ∈ T
  · have hb : unitExponent K w b = Multiplicative.ofAdd (-Multiplicative.toAdd (y w)) := by
      simp only [b, map_prod]
      rw [Finset.prod_eq_single_of_mem w hwT (fun v hvT hvw => hother v hvT hvw), map_zpow,
        ← ofAdd_toAdd (unitExponent K w (π w)), (hπ w hw).1, ← ofAdd_zsmul]
      simp
    rw [hb, ← hy w hw, ← mul_pow, ← ofAdd_toAdd (y w), ← ofAdd_add]
    simp
  · have hb : unitExponent K w b = 1 := by
      simp only [b, map_prod]
      exact Finset.prod_eq_one fun v hvT => hother v hvT (fun h => hwT (h ▸ hvT))
    have h1 : unitExponent K w a = 1 := by
      by_contra h
      exact hwT ((hT w).mpr ⟨h, hw⟩)
    rw [hb, h1, one_pow, one_mul]

/-- The power Selmer group has finite image in `Kˣ / (Kˣ)ⁿ`: it lies in the image of the
`S'`-units for a finite `S' ⊇ S` with global uniformizers, and `[U_{S'} : U_{S'}ⁿ]` is finite
because the `S'`-units are finitely generated with finite `n`-torsion. -/
theorem finite_map_powerSelmer {n : ℕ} (hn : n ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite ((powerSelmer K n S).map (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)) := by
  obtain ⟨S', hSS', hS'⟩ := exists_hasGlobalUniformizers K S
  let P := (powMonoidHom n : Kˣ →* Kˣ).range
  let φ : sUnits K S' →* Kˣ ⧸ P := (QuotientGroup.mk' P).comp (sUnits K S').subtype
  have hle : (powerSelmer K n S).map (QuotientGroup.mk' P) ≤ φ.range := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, hu, b, rfl⟩ := exists_sUnit_mul_pow_of_mem_powerSelmer hSS' hS' ha
    refine ⟨⟨u, hu⟩, ?_⟩
    change (QuotientGroup.mk' P) u = (QuotientGroup.mk' P) (u * b ^ n)
    refine QuotientGroup.eq.mpr ⟨b, ?_⟩
    rw [powMonoidHom_apply]
    group
  have hker : (powMonoidHom n : sUnits K S' →* sUnits K S').range ≤ φ.ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩
  have hfinker : Finite (powMonoidHom n : sUnits K S' →* sUnits K S').ker := by
    have : NeZero n := ⟨hn⟩
    let ι : (powMonoidHom n : sUnits K S' →* sUnits K S').ker → rootsOfUnity n K :=
      fun x => ⟨((x : sUnits K S') : Kˣ), by
        rw [mem_rootsOfUnity]
        have h := congrArg Subtype.val (MonoidHom.mem_ker.mp x.2)
        simpa using h⟩
    refine Finite.of_injective ι fun x y h => ?_
    have h' := congrArg (fun z : rootsOfUnity n K => (z : Kˣ)) h
    exact Subtype.ext (Subtype.ext h')
  have hidx : (powMonoidHom n : sUnits K S' →* sUnits K S').range.FiniteIndex := by
    refine ⟨?_⟩
    rw [index_pow_range n hn]
    exact mul_ne_zero (pow_ne_zero _ hn) Nat.card_pos.ne'
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hker
  have : Finite φ.range :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).toEquiv
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end Langlands.Global.Arithmetic.IdeleSUnits
