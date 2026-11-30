import Langlands.GroupScheme.Examples.SU3RootGradedIndex
import Langlands.FieldTheory.HenselianSeparableDepthBasis
import Langlands.LocalField.ResidueNormalization

/-!
# Residue indices of the prolonged valuation

Let `v` be a valuation `K → ℤ ∪ {0}` with Henselian valuation ring, `L / K` a finite separable
extension of degree `n` and `w = henselianSeparableAddValuation v hH L` the prolonged additive
valuation, which is `-log v` on `K`. So `w` takes integer values on `K^×`, and every integer is
such a value when `v` is surjective, as it is in the main results below. Write `w_K` for the
restriction of `w` to `K`.
For an additive valuation `ω`, `residueIndex ω = [{ω ≥ 0} : {ω > 0}]` (the cardinality of the
residue ring, or `0` if it is infinite).

This module proves:
* `relIndex_valuationBall_one`: `[{w ≥ 0} : {w ≥ 1}] = (residueIndex w_K) ^ n`. The ball
  `{w ≥ 0}` is free over the valuation ring `O_K` with a basis that is also a `K`-basis of `L`
  (`henselianSeparableDepthFieldBasis`), and `{w ≥ 1}` is its product with a uniformizer of `K`.
* `residueIndex_of_integer_values`: if `w` takes integer values on `L^×` (ramification index
  `1`; over a nonarchimedean local field, the unramified case), then
  `residueIndex w = (residueIndex w_K) ^ n`;
* `residueIndex_of_half_integer_values`: if `n = 2` and `w` takes half-integer values on `L^×`
  and the value `1/2` (ramification index `2`), then `residueIndex w = residueIndex w_K`;
* `residueIndex_comap_algebraMap_localField`: for a nonarchimedean local field `F` with its
  normalized valuation, `residueIndex w_F = #𝓀[F]`.

It also proves `residueIndex_comap_of_surjective`: restriction along a surjective ring map
does not change the residue index.
-/

noncomputable section

universe u v

open scoped ValuativeRel

namespace Langlands.GroupScheme.SU3Root

/-- Restriction along a ring homomorphism, evaluated. -/
@[simp] theorem addValuation_comap_apply {A B : Type*} [Ring A] [Ring B]
    (ω : AddValuation B (WithTop ℝ)) (f : A →+* B) (x : A) : ω.comap f x = ω (f x) := rfl

/-- Multiplication by an element of value `ρ` shifts balls by `ρ`. -/
theorem mul_mem_valuationBall_iff {M : Type*} [Ring M] (ω : AddValuation M (WithTop ℝ))
    {u : M} {ρ : ℝ} (hu : ω u = ρ) (r : ℝ) (x : M) :
    u * x ∈ valuationBall ω (r + ρ) ↔ x ∈ valuationBall ω r := by
  rw [mem_valuationBall, mem_valuationBall, ω.map_mul, hu, add_comm (ρ : WithTop ℝ)]
  generalize ω x = t
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe t =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    constructor <;> intro h <;> linarith

/-- **Residue indices along surjections.** Restricting an additive valuation along a surjective
ring homomorphism does not change its residue index. -/
theorem residueIndex_comap_of_surjective {A B : Type*} [Ring A] [Ring B]
    (ω : AddValuation B (WithTop ℝ)) {f : A →+* B} (hf : Function.Surjective f) :
    residueIndex (ω.comap f) = residueIndex ω := by
  have h1 : valuationBall (ω.comap f) 0 = (valuationBall ω 0).comap f.toAddMonoidHom := by
    ext x
    rfl
  have h2 : valuationStrictBall (ω.comap f) 0 =
      (valuationStrictBall ω 0).comap f.toAddMonoidHom := by
    ext x
    rfl
  unfold residueIndex
  rw [h1, h2, AddSubgroup.relIndex_comap,
    AddSubgroup.map_comap_eq_self_of_surjective (f := f.toAddMonoidHom) hf]

/-- If every nonzero value is an integer, the strict ball at `0` is the ball at `1`. -/
theorem valuationStrictBall_zero_eq_of_integer_values {M : Type*} [Ring M]
    (ω : AddValuation M (WithTop ℝ))
    (hint : ∀ y : M, y ≠ 0 → ∃ n : ℤ, ω y = ((n : ℝ) : WithTop ℝ)) :
    valuationStrictBall ω 0 = valuationBall ω 1 := by
  ext y
  rw [mem_valuationStrictBall, mem_valuationBall]
  by_cases hy : y = 0
  · simp [hy, AddValuation.map_zero]
  obtain ⟨n, hn⟩ := hint y hy
  rw [hn, WithTop.coe_lt_coe, WithTop.coe_le_coe]
  constructor
  · intro h
    have : (0 : ℤ) < n := by exact_mod_cast h
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  · intro h
    have : (1 : ℤ) ≤ n := by exact_mod_cast h
    exact_mod_cast (show (0 : ℤ) < n by omega)

/-- If every nonzero value is a half-integer, the strict ball at `0` is the ball at `1/2`. -/
theorem valuationStrictBall_zero_eq_of_half_integer_values {M : Type*} [Ring M]
    (ω : AddValuation M (WithTop ℝ))
    (hhalf : ∀ y : M, y ≠ 0 → ∃ n : ℤ, ω y = (((n : ℝ) / 2 : ℝ) : WithTop ℝ)) :
    valuationStrictBall ω 0 = valuationBall ω (1 / 2) := by
  ext y
  rw [mem_valuationStrictBall, mem_valuationBall]
  by_cases hy : y = 0
  · simp [hy, AddValuation.map_zero]
  obtain ⟨n, hn⟩ := hhalf y hy
  rw [hn, WithTop.coe_lt_coe, WithTop.coe_le_coe]
  constructor
  · intro h
    have : (0 : ℤ) < n := by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    linarith
  · intro h
    have : (1 : ℝ) ≤ n := by linarith
    linarith

/-- If every nonzero value is a half-integer, the strict ball at `1/2` is the ball at `1`. -/
theorem valuationStrictBall_half_eq_of_half_integer_values {M : Type*} [Ring M]
    (ω : AddValuation M (WithTop ℝ))
    (hhalf : ∀ y : M, y ≠ 0 → ∃ n : ℤ, ω y = (((n : ℝ) / 2 : ℝ) : WithTop ℝ)) :
    valuationStrictBall ω (1 / 2) = valuationBall ω 1 := by
  ext y
  rw [mem_valuationStrictBall, mem_valuationBall]
  by_cases hy : y = 0
  · simp [hy, AddValuation.map_zero]
  obtain ⟨n, hn⟩ := hhalf y hy
  rw [hn, WithTop.coe_lt_coe, WithTop.coe_le_coe]
  constructor
  · intro h
    have : (1 : ℤ) < n := by
      have : (1 : ℝ) < n := by linarith
      exact_mod_cast this
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
    linarith
  · intro h
    have : (2 : ℝ) ≤ n := by linarith
    linarith

theorem valuationBall_one_le_valuationStrictBall_zero {M : Type*} [Ring M]
    (ω : AddValuation M (WithTop ℝ)) : valuationBall ω 1 ≤ valuationStrictBall ω 0 := by
  intro x hx
  rw [mem_valuationBall] at hx
  rw [mem_valuationStrictBall]
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hx

theorem valuationStrictBall_le_valuationBall {M : Type*} [Ring M]
    (ω : AddValuation M (WithTop ℝ)) (r : ℝ) : valuationStrictBall ω r ≤ valuationBall ω r := by
  intro x hx
  rw [mem_valuationStrictBall] at hx
  rw [mem_valuationBall]
  exact le_of_lt hx

end Langlands.GroupScheme.SU3Root

namespace Langlands.FieldTheory

open Langlands.GroupScheme.SU3Root

variable {K : Type u} [Field K]
  (v : Valuation K (WithZero (Multiplicative ℤ)))
  (hH : HenselianLocalRing v.valuationSubring)
  (L : Type v) [Field L] [Algebra K L] [Algebra.IsSeparable K L]

/-- The prolonged valuation takes integer values on `K^×`. -/
theorem henselianSeparableAddValuation_base_int {a : K} (ha : a ≠ 0) :
    ∃ n : ℤ, henselianSeparableAddValuation v hH L (algebraMap K L a) =
      ((n : ℝ) : WithTop ℝ) :=
  ⟨_, henselianSeparableAddValuation_base v hH L ha⟩

/-- The ball at `0` of the restriction to `K` is the valuation ring of `v`. -/
theorem mem_valuationBall_comap_algebraMap_zero_iff (x : K) :
    x ∈ valuationBall ((henselianSeparableAddValuation v hH L).comap (algebraMap K L)) 0 ↔
      x ∈ v.valuationSubring := by
  rw [mem_valuationBall, addValuation_comap_apply, WithTop.coe_zero]
  exact henselianSeparableAddValuation_base_nonneg_iff v hH L x

variable (hv : Function.Surjective v)
include hv

/-- **The index of the first congruence ball.** `[{w ≥ 0} : {w ≥ 1}] = (residueIndex w_K) ^ n`
for `n = [L : K]`. -/
theorem relIndex_valuationBall_one [FiniteDimensional K L] :
    (valuationBall (henselianSeparableAddValuation v hH L) 1).relIndex
        (valuationBall (henselianSeparableAddValuation v hH L) 0) =
      residueIndex ((henselianSeparableAddValuation v hH L).comap (algebraMap K L)) ^
        Module.finrank K L := by
  classical
  set w := henselianSeparableAddValuation v hH L with hwdef
  set wK := w.comap (algebraMap K L) with hwKdef
  set n := Module.finrank K L with hn
  obtain ⟨ϖ, hϖ0, hϖ⟩ := henselianSeparableAddValuation_exists_base_value v hH L hv 1
  have hϖ' : w (algebraMap K L ϖ) = ((1 : ℝ) : WithTop ℝ) := by
    rw [hwdef, hϖ, Int.cast_one]
  have hϖK : wK ϖ = ((1 : ℝ) : WithTop ℝ) := by
    rw [hwKdef, addValuation_comap_apply, hϖ']
  have hϖL : algebraMap K L ϖ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hϖ0
  set b := henselianSeparableDepthFieldBasis v hH L hv 0 with hbdef
  let f : L →+ (Fin n → K) := b.equivFun.toLinearMap.toAddMonoidHom
  have hf : ∀ x i, f x i = b.repr x i := fun _ _ => rfl
  set O : AddSubgroup K := valuationBall wK 0 with hOdef
  set P : AddSubgroup K := valuationBall wK 1 with hPdef
  -- The two balls in coordinates.
  have h0 : ∀ x : L, x ∈ valuationBall w 0 ↔ ∀ i, f x i ∈ O := by
    intro x
    have := henselianSeparableDepthFieldBasis_mem_iff v hH L hv 0 x
    rw [mem_henselianSeparableDepthLattice] at this
    rw [mem_valuationBall, this]
    exact forall_congr' fun i => (mem_valuationBall_comap_algebraMap_zero_iff v hH L _).symm
  have hP : ∀ a : K, ϖ⁻¹ * a ∈ O ↔ a ∈ P := by
    intro a
    have := mul_mem_valuationBall_iff wK hϖK 0 (ϖ⁻¹ * a)
    rwa [mul_inv_cancel_left₀ hϖ0, zero_add, Iff.comm] at this
  have h1 : ∀ x : L, x ∈ valuationBall w 1 ↔ ∀ i, f x i ∈ P := by
    intro x
    have hx := mul_mem_valuationBall_iff w hϖ' 0 ((algebraMap K L ϖ)⁻¹ * x)
    rw [mul_inv_cancel_left₀ hϖL, zero_add] at hx
    rw [hx, h0]
    have hcoord : ∀ i, f ((algebraMap K L ϖ)⁻¹ * x) i = ϖ⁻¹ * f x i := by
      intro i
      rw [← map_inv₀, ← Algebra.smul_def, hf, hf, map_smul]
      rfl
    simp only [hcoord, hP]
  have hball0 : valuationBall w 0 = (AddSubgroup.pi Set.univ fun _ : Fin n => O).comap f := by
    ext x
    rw [h0, AddSubgroup.mem_comap, AddSubgroup.mem_pi]
    simp
  have hball1 : valuationBall w 1 = (AddSubgroup.pi Set.univ fun _ : Fin n => P).comap f := by
    ext x
    rw [h1, AddSubgroup.mem_comap, AddSubgroup.mem_pi]
    simp
  have hfs : Function.Surjective f := b.equivFun.surjective
  rw [hball0, hball1, AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hfs]
  -- The index of a product of balls.
  let g : (Fin n → O) →+ (Fin n → K) := AddMonoidHom.compLeft O.subtype (Fin n)
  have hg : (⊤ : AddSubgroup (Fin n → O)).map g = AddSubgroup.pi Set.univ fun _ => O := by
    ext y
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, AddSubgroup.mem_pi,
      Set.mem_univ, forall_const]
    constructor
    · rintro ⟨z, rfl⟩ i
      exact (z i).property
    · intro hy
      exact ⟨fun i => ⟨y i, hy i⟩, rfl⟩
  have hgP : (AddSubgroup.pi Set.univ fun _ : Fin n => P).comap g =
      AddSubgroup.pi Set.univ fun _ => P.comap O.subtype := by
    ext y
    exact Iff.rfl
  rw [← hg, ← AddSubgroup.relIndex_comap, hgP, AddSubgroup.relIndex_top_right,
    AddSubgroup.index_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [residueIndex, valuationStrictBall_zero_eq_of_integer_values wK]
  · rfl
  · intro a ha
    exact henselianSeparableAddValuation_base_int v hH L ha

/-- **Residue index for integer values.** If the prolonged valuation takes integer values on
`L^×` (ramification index `1`), then `residueIndex w = (residueIndex w_K) ^ [L : K]`. -/
theorem residueIndex_of_integer_values [FiniteDimensional K L]
    (hint : ∀ y : L, y ≠ 0 →
      ∃ n : ℤ, henselianSeparableAddValuation v hH L y = ((n : ℝ) : WithTop ℝ)) :
    residueIndex (henselianSeparableAddValuation v hH L) =
      residueIndex ((henselianSeparableAddValuation v hH L).comap (algebraMap K L)) ^
        Module.finrank K L := by
  rw [← relIndex_valuationBall_one v hH L hv, residueIndex,
    valuationStrictBall_zero_eq_of_integer_values _ hint]

/-- **Residue index for half-integer values.** If `[L : K] = 2` and the prolonged
valuation takes half-integer values on `L^×` and the value `1/2`, then
`residueIndex w = residueIndex w_K`. -/
theorem residueIndex_of_half_integer_values [FiniteDimensional K L]
    (h2 : Module.finrank K L = 2)
    (hhalf : ∀ y : L, y ≠ 0 →
      ∃ n : ℤ, henselianSeparableAddValuation v hH L y = (((n : ℝ) / 2 : ℝ) : WithTop ℝ))
    (hπ : ∃ π : L, henselianSeparableAddValuation v hH L π = ((1 / 2 : ℝ) : WithTop ℝ)) :
    residueIndex (henselianSeparableAddValuation v hH L) =
      residueIndex ((henselianSeparableAddValuation v hH L).comap (algebraMap K L)) := by
  set w := henselianSeparableAddValuation v hH L with hwdef
  have hmul := AddSubgroup.relIndex_mul_relIndex (valuationBall w 1) (valuationStrictBall w 0)
    (valuationBall w 0) (valuationBall_one_le_valuationStrictBall_zero w)
    (valuationStrictBall_le_valuationBall w 0)
  rw [relIndex_valuationBall_one v hH L hv, h2] at hmul
  have hfirst : (valuationBall w 1).relIndex (valuationStrictBall w 0) = residueIndex w := by
    rw [← valuationStrictBall_half_eq_of_half_integer_values w hhalf,
      valuationStrictBall_zero_eq_of_half_integer_values w hhalf]
    exact Parameters.relIndex_valuationStrictBall w hπ
  rw [hfirst, ← residueIndex, pow_two] at hmul
  exact Nat.mul_self_inj.mp hmul

end Langlands.FieldTheory

namespace Langlands.FieldTheory

open Langlands.GroupScheme.SU3Root

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (hH : HenselianLocalRing (FML.normalizedMultiplicativeValuation F).valuationSubring)
  (L : Type v) [Field L] [Algebra F L] [Algebra.IsSeparable F L]

/-- **The residue index of a local field.** For a nonarchimedean local field `F` with its
normalized valuation, the restriction to `F` of the prolonged valuation has residue index
`#𝓀[F]`. -/
theorem residueIndex_comap_algebraMap_localField :
    residueIndex ((henselianSeparableAddValuation (FML.normalizedMultiplicativeValuation F)
        hH L).comap (algebraMap F L)) = Nat.card 𝓀[F] := by
  set ω := (henselianSeparableAddValuation (FML.normalizedMultiplicativeValuation F)
    hH L).comap (algebraMap F L) with hωdef
  -- Values of `ω` against the normalized order.
  have hcmp : ∀ x : F, ((((0 : ℝ) : WithTop ℝ) ≤ ω x ↔ 0 ≤ FML.ord F x) ∧
      (((0 : ℝ) : WithTop ℝ) < ω x ↔ 0 < FML.ord F x)) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp [hωdef, AddValuation.map_zero]
    rw [hωdef, addValuation_comap_apply, henselianSeparableAddValuation_base _ hH L hx,
      FML.ord_of_ne_zero F hx]
    generalize -WithZero.log (FML.normalizedMultiplicativeValuation F x) = m
    rw [WithTop.coe_le_coe, WithTop.coe_lt_coe, ← WithTop.coe_zero, WithTop.coe_le_coe,
      WithTop.coe_lt_coe]
    exact ⟨⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩,
      ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩⟩
  let ι : FML.ringOfIntegers F →+ F := (FML.ringOfIntegers F).subtype.toAddMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective
  have hball : valuationBall ω 0 = (⊤ : AddSubgroup (FML.ringOfIntegers F)).map ι := by
    ext x
    simp only [mem_valuationBall, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and]
    rw [(hcmp x).1, FML.ord_nonneg_iff_mem_integer]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.property
  have hsball : valuationStrictBall ω 0 =
      (IsLocalRing.maximalIdeal (FML.ringOfIntegers F)).toAddSubgroup.map ι := by
    ext x
    simp only [mem_valuationStrictBall, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    rw [(hcmp x).2]
    constructor
    · intro hx
      have hxO : x ∈ FML.ringOfIntegers F :=
        (FML.ord_nonneg_iff_mem_integer F x).mp hx.le
      exact ⟨⟨x, hxO⟩, (FML.mem_maximalIdeal_iff_ord_pos F ⟨x, hxO⟩).mpr hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (FML.mem_maximalIdeal_iff_ord_pos F y).mp hy
  rw [residueIndex, hball, hsball, AddSubgroup.relIndex_map_map_of_injective _ _ hι,
    AddSubgroup.relIndex_top_right]
  exact Submodule.cardQuot_apply _

end Langlands.FieldTheory
