import Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
import Langlands.Covering.KazhdanPatterson.KPStarSignNonvanishing
import Langlands.KTheory.NumberFieldHilbertSteinberg

/-! # Finite support of rational star signs -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter LocalField LocalClassField ValuativeRel KTheory JacquetLanglands
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open scoped NNReal

variable {r n : ℕ}

private theorem diagonal_bound {E : Type} [NormedField E] [IsUltrametricDist E]
    (g h : GeneralLinear r E) (d : Fin r → Eˣ)
    (hd : h⁻¹ * g * h = diagonalUnits d) (hg : ∀ i j, ‖g.val i j‖ ≤ 1) (i : Fin r) :
    ‖(d i : E)‖ ≤ 1 := by
  have heq : g * h = h * diagonalUnits d := by rw [← hd, ← mul_assoc, mul_inv_cancel_left]
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖h.val j i‖)
    ⟨i, Finset.mem_univ _⟩
  have hpos : 0 < ‖h.val j i‖ := by
    by_contra! hle
    have hz (k : Fin r) : h.val k i = 0 := norm_le_zero_iff.mp ((hj k (Finset.mem_univ k)).trans hle)
    have hb := congrArg (fun M : Matrix (Fin r) (Fin r) E => M i i) h.inv_val
    simp [Matrix.mul_apply, hz] at hb
  have hm := congrArg (fun a : GeneralLinear r E => a.val j i) heq
  simp only [Units.val_mul, diagonalUnits_val, Matrix.mul_diagonal] at hm
  rw [Matrix.mul_apply] at hm
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_one, ← norm_mul, ← hm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg j k)).trans (hj k (Finset.mem_univ _))

open private kpStarSign_eq_one_of_split exists_diagonalUnits_of_regular_pow
  base_norm_eq_one_iff map_kpRootSumDiscriminant from
    Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NeZero (2 : F)]

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F

/-- The extra sign is trivial when the matrix and its inverse are integral and both two
and the root-sum discriminant are units. -/
theorem kpStarSign_eq_one_of_unit_rootSum (g : GeneralLinear r F)
    (hreg : IsRegularSemisimple (g ^ n)) (h₂ : valuation F (2 : F) = 1)
    (hg : ∀ i j, valuation F (g.val i j) ≤ 1)
    (hi : ∀ i j, valuation F (g⁻¹.val i j) ≤ 1)
    (hR : valuation F (kpRootSumDiscriminant g.val) = 1) : kpStarSign g = 1 := by
  classical
  let E := (g ^ n).val.charpoly.SplittingField
  let := FiniteExtension.normedField F E
  let := FiniteExtension.normedAlgebra F E
  let := FiniteExtension.ultrametric F E
  let φ : GeneralLinear r F →* GeneralLinear r E := Matrix.GeneralLinearGroup.map (algebraMap F E)
  obtain ⟨h, d, hd⟩ := exists_diagonalUnits_of_regular_pow g hreg
  change h⁻¹ * φ g * h = diagonalUnits d at hd
  have hbd (a : GeneralLinear r F) (ha : ∀ i j, valuation F (a.val i j) ≤ 1) (i j : Fin r) :
      ‖(φ a).val i j‖ ≤ 1 := by
    change ‖algebraMap F E (a.val i j)‖ ≤ 1
    rw [norm_algebraMap', ← norm_one (α := F), LocalGalois.localNormedField_le, map_one]
    exact ha i j
  have hinv : h⁻¹ * φ g⁻¹ * h = diagonalUnits d⁻¹ := by
    rw [map_inv, map_inv, ← hd, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  have hu (i : Fin r) : ‖(d i : E)‖ = 1 := by
    refine le_antisymm (diagonal_bound _ h d hd (hbd g hg) i) ?_
    have hb := diagonal_bound _ h _ hinv (hbd g⁻¹ hi) i
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.mpr (d i).ne_zero)] at hb
    exact hb
  have : NeZero (2 : E) :=
    ⟨fun hz => two_ne_zero ((algebraMap F E).injective (by rw [map_ofNat, map_zero]; exact hz))⟩
  have hp : (∏ p : KPIndexPair r, ‖(d p.1.1 : E) + d p.1.2‖₊) = 1 := by
    apply NNReal.eq
    have he := (base_norm_eq_one_iff _).mpr hR
    rw [← norm_algebraMap' E, map_kpRootSumDiscriminant] at he
    change ‖kpRootSumDiscriminant (φ g).val‖ = 1 at he
    rw [← kpRootSumDiscriminant_conj h, hd, diagonalUnits_val, kpRootSumDiscriminant_diagonal,
      norm_prod] at he
    simpa only [NNReal.coe_prod, coe_nnnorm, NNReal.coe_one] using he
  have hu' := (Finset.prod_eq_one_iff_of_le_one (f := fun p : KPIndexPair r =>
      ‖(d p.1.1 : E) + d p.1.2‖₊) (s := Finset.univ) (by
    intro p _
    exact NNReal.coe_le_coe.mp ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hu p.1.1).le (hu p.1.2).le)))).mp hp
  apply kpStarSign_eq_one_of_split g h₂ h d hd
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact congrArg NNReal.toReal (hu' ⟨(i, j), hij⟩ (Finset.mem_univ _))
  · rw [← two_mul, norm_mul, hu, mul_one, ← map_ofNat (algebraMap F E), norm_algebraMap',
      (base_norm_eq_one_iff _).mpr h₂]
  · rw [add_comm]
    exact congrArg NNReal.toReal (hu' ⟨(j, i), hij⟩ (Finset.mem_univ _))

end Local

open GlobalClassFieldTheory.Reciprocity NumberField IsDedekindDomain BaseChange
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K]

private theorem almost_integral_matrix (x : GeneralLinear r K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ i j,
      HeightOneSpectrum.adicAbv K v (x.val i j) ≤ 1 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : x.val i j = 0
  · simp [h]
  exact (eventually_adicAbv_eq_one h).mono fun _ hv => hv.le

private theorem valuation_base_unit (v : HeightOneSpectrum (𝓞 K)) {a : K}
    (ha : HeightOneSpectrum.adicAbv K v a = 1) :
    valuation (HeightOneSpectrum.adicAbv K v).Completion
      (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a) = 1 := by
  rw [← map_one (valuation (HeightOneSpectrum.adicAbv K v).Completion), le_antisymm_iff,
    ← Valuation.vle_iff_le, ← Valuation.vle_iff_le, finitePlaceCompletion_vle_iff,
    finitePlaceCompletion_vle_iff, norm_algebraMap_finitePlaceCompletion, ha, norm_one]
  exact ⟨le_rfl, le_rfl⟩

variable [NeZero n]

/-- The extra finite signs of a rational element with regular semisimple power are
trivial at all but finitely many places. -/
theorem kpTraceFiniteSign_eventually (x : GeneralLinear r K)
    (hx : IsRegularSemisimple (x ^ n)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, kpTraceFiniteSign v n x = 1 := by
  by_cases he : Even n
  · have hR := (kpStarSignNonvanishing (NeZero.ne n) he x hx).1
    filter_upwards [eventually_adicAbv_eq_one (two_ne_zero (α := K)),
      eventually_adicAbv_eq_one hR, almost_integral_matrix x, almost_integral_matrix x⁻¹]
      with v h₂ hv hg hi
    let F := (HeightOneSpectrum.adicAbv K v).Completion
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have hr : IsRegularSemisimple ((baseChange K F r x) ^ n) := by
      rw [← map_pow]
      exact isRegularSemisimple_baseChange hx
    have hu (b : GeneralLinear r K) (hb : ∀ i j, HeightOneSpectrum.adicAbv K v (b.val i j) ≤ 1)
        (i j : Fin r) : valuation F ((baseChange K F r b).val i j) ≤ 1 := by
      change valuation F (algebraMap K F (b.val i j)) ≤ 1
      rw [← map_one (valuation F), ← Valuation.vle_iff_le, finitePlaceCompletion_vle_iff,
        norm_algebraMap_finitePlaceCompletion, norm_one]
      exact hb i j
    have h₂' := valuation_base_unit v h₂
    rw [map_ofNat] at h₂'
    have hv' := valuation_base_unit v hv
    rw [map_kpRootSumDiscriminant] at hv'
    rw [kpTraceFiniteSign, dite_eq_left he, kpStarSign_eq_one_of_unit_rootSum _ hr h₂' (hu x hg)
      (by rw [← map_inv]; exact hu x⁻¹ hi) hv', map_one]
  · exact Eventually.of_forall fun v => by rw [kpTraceFiniteSign, dite_eq_right he]

/-- Complete the finite star coefficients with a prescribed family at infinity. -/
def kpTraceSignFamily (x : GeneralLinear r K) (s : InfinitePlace K → rootsOfUnity n K) :
    NumberFieldPlace K → rootsOfUnity n K :=
  Sum.elim (fun v => kpTraceFiniteSign v n x) s

theorem kpTraceSignFamily_finite (x : GeneralLinear r K) (hx : IsRegularSemisimple (x ^ n))
    (s : InfinitePlace K → rootsOfUnity n K) : Function.HasFiniteMulSupport (kpTraceSignFamily x s) := by
  refine (((eventually_cofinite.mp (kpTraceFiniteSign_eventually x hx)).image Sum.inl).union
    (Set.finite_range Sum.inr)).subset ?_
  rintro (v | w) hv
  · exact Or.inl ⟨v, hv, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

theorem kpTraceStarFamily_of_product {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
    (C : KPTraceCoverData hζ r c) (x : GeneralLinear r K) (hx : IsRegularSemisimple (x ^ n))
    (s : InfinitePlace K → rootsOfUnity n K) (hp : (∏ᶠ w, kpTraceSignFamily x s w) = 1) :
    kpTraceStarFamily C x (kpTraceSignFamily x s) :=
  kpTrace_exists_star_family C x _ (kpTraceSignFamily_finite x hx s) hp (fun _ => rfl)

end Langlands.KazhdanPatterson
