import Langlands.Representation.NormalizedIntertwining.TemperedDecay
import Langlands.Representation.NormalizedIntertwining.UnnormalizedRegion

/-!
# Each point of the strict tempered range lies in a tempered decay region

If `Re(s_k - s_l) > 0` for every inversion `(k, l)` of `σ`, then for some `0 < t ≤ 1/2` the
parameter character `χ_s` lies in the tempered decay region with `ε = t` and slack `q^t`. The
proof computes `|δ_P^{1/2}|` at the diagonal uniformizers from the explicit block modulus. See the
paired Markdown.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped NNReal ENNReal BigOperators

namespace Langlands.NormalizedIntertwining.TemperedStrict

open GeneralLinear Geometric Aubert.General
open Langlands.GeneralLinear.PositiveSpherical Langlands.GeneralLinear.IwasawaMinor
open Langlands.Plancherel
open Langlands.NormalizedIntertwining.Unnormalized

universe uF

/-! ### Sums over the blocks before and after a block -/

section Sums

theorem sum_castLE_eq_sum_filter {L : ℕ} (f : Fin L → ℕ) (b : Fin L) :
    ∑ i : Fin b.val, f (Fin.castLE b.2.le i) =
      ∑ i ∈ Finset.univ.filter (fun i => i < b), f i := by
  refine Finset.sum_bij (fun i _ => Fin.castLE b.2.le i) (fun i _ => ?_)
    (fun i _ j _ h => Fin.castLE_injective _ h) (fun j hj => ?_) (fun i _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.lt_def.mpr (by simp)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val, Fin.lt_def.mp hj⟩, Finset.mem_univ _, ?_⟩
    ext
    simp

theorem sum_filter_lt_add_add_sum_filter_gt {L : ℕ} (f : Fin L → ℕ) (b : Fin L) :
    ∑ i ∈ Finset.univ.filter (fun i => i < b), f i + f b +
        ∑ i ∈ Finset.univ.filter (fun i => b < i), f i = ∑ i, f i := by
  have h : ∀ i, f i = ((if i < b then f i else 0) + (if i = b then f i else 0)) +
      (if b < i then f i else 0) := by
    intro i
    rcases lt_trichotomy i b with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · subst h
      simp
    · simp [h, h.ne', not_lt_of_gt h]
  conv_rhs => rw [Finset.sum_congr rfl fun i _ => h i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_ite_eq']
  simp

/-- The block modulus product at an element whose only nontrivial block determinant norm is
`u`, at block `b`. -/
theorem prod_modulus_ite {G : Type*} [CommGroup G] {L : ℕ} (n : Fin L → ℕ) (b : Fin L) (u : G) :
    ∏ i : Fin L, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (if b = i then u else 1) ^ n j / (if b = j then u else 1) ^ n i =
      u ^ (((∑ j ∈ Finset.univ.filter (fun j => b < j), n j : ℕ) : ℤ) -
        ((∑ i ∈ Finset.univ.filter (fun i => i < b), n i : ℕ) : ℤ)) := by
  have hfac : ∀ i j : Fin L, (if b = i then u else 1) ^ n j / (if b = j then u else 1) ^ n i =
      u ^ ((if b = i then (n j : ℤ) else 0) - (if b = j then (n i : ℤ) else 0)) := by
    intro i j
    rw [_root_.zpow_sub, div_eq_mul_inv]
    congr 1 <;> split_ifs <;> simp
  simp_rw [hfac]
  rw [Finset.prod_congr rfl fun i _ =>
    Langlands.Conductor.OrderedUnramifiedProductComparison.prod_zpow_eq_zpow_sum u _ _,
    Langlands.Conductor.OrderedUnramifiedProductComparison.prod_zpow_eq_zpow_sum]
  congr 1
  simp only [Finset.sum_sub_distrib]
  have h1 : ∀ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if b = i then (n j : ℤ) else 0) =
        if b = i then ∑ j ∈ Finset.univ.filter (fun j => i < j), (n j : ℤ) else 0 := by
    intro i
    split_ifs <;> simp
  have h2 : ∀ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if b = j then (n i : ℤ) else 0) = if i < b then (n i : ℤ) else 0 := by
    intro i
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i,
    Finset.sum_ite_eq, ← Finset.sum_filter]
  simp

end Sums

/-! ### The weights of the parameter characters -/

section Region

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance temperedRegionFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance temperedRegionFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance temperedRegionFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance temperedRegionFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance temperedRegionFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance temperedRegionGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance temperedRegionGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))

/-- The number of coordinates in the blocks before `b`. -/
def sizeBefore (b : Fin B.length) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => i < b), B.size i

/-- The number of coordinates in the blocks after `b`. -/
def sizeAfter (b : Fin B.length) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => b < i), B.size i

theorem sizeBefore_add_add_sizeAfter (b : Fin B.length) :
    sizeBefore B b + B.size b + sizeAfter B b = m + 1 := by
  rw [sizeBefore, sizeAfter, sum_filter_lt_add_add_sum_filter_gt, B.sum_eq]

theorem index_val_eq_sizeBefore_add (b : Fin B.length) (j : Fin (B.size b)) :
    ((B.index b j : Fin (m + 1)) : ℕ) = sizeBefore B b + j := by
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  rw [sum_castLE_eq_sum_filter]
  rfl

/-- `δ_P(ϖ_a) = |ϖ| ^ (after - before)`, with `before` and `after` the numbers of coordinates in
the blocks before and after the block of `a`. -/
theorem closedRestrictCharacter_torusLevi_mulSingle (a : Fin (m + 1)) :
    HaarModulus.closedRestrictCharacter (B.unipotentSubgroup F.Carrier)
      (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
      B.generalSemidirectDecomposition.levi_le_normalizer
      (torusLevi F B (Pi.mulSingle a (uniformizerUnit F))) =
    F.canonicalTopologicalData.normalizedAbsUnits (uniformizerUnit F) ^
      ((sizeAfter B (blockIndex B a) : ℤ) - (sizeBefore B (blockIndex B a) : ℤ)) := by
  have hM := B.generalLeviModulus_eq (F.canonicalTopologicalData.leviModulus B)
    (Parabolic.generalLinearModulusCompatibility F F.canonicalTopologicalData B)
  rw [hM, MonoidHom.comp_apply, PadicField.TopologicalData.leviModulus_apply]
  have hD : ∀ i, F.canonicalTopologicalData.determinantNorm (B.size i)
      ((B.leviEquiv F.Carrier).symm.toMonoidHom
        (torusLevi F B (Pi.mulSingle a (uniformizerUnit F))) i) =
      if blockIndex B a = i then
        F.canonicalTopologicalData.normalizedAbsUnits (uniformizerUnit F) else 1 := by
    intro i
    change F.canonicalTopologicalData.normalizedAbsUnits
      (blockDeterminants F B (torusLevi F B (Pi.mulSingle a (uniformizerUnit F))) i) = _
    rw [blockDeterminants_torusLevi_mulSingle]
    split_ifs <;> simp
  simp_rw [hD]
  exact prod_modulus_ite _ _ _

/-- `|δ_P^{1/2}(x)| = √δ_P(x)`. -/
theorem norm_closedHalfCharacter (x : B.leviSubgroup F.Carrier) :
    ‖((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        B.generalSemidirectDecomposition.levi_le_normalizer x : ℂˣ) : ℂ)‖ =
      Real.sqrt (((HaarModulus.closedRestrictCharacter (B.unipotentSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        B.generalSemidirectDecomposition.levi_le_normalizer x : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  simp only [HaarModulus.closedHalfCharacter, Jacquet.complexCharacter_apply,
    Jacquet.positiveHalfCharacter_apply, Complex.norm_real, Real.norm_eq_abs, Real.coe_sqrt]
  exact abs_of_nonneg (Real.sqrt_nonneg _)

theorem one_lt_residueCardinality : (1 : ℝ) < LocalField.residueCardinality F.Carrier := by
  exact_mod_cast LocalField.residueCardinality_gt_one F.Carrier

/-- `|ϖ| = q⁻¹`. -/
theorem normalizedAbsUnits_uniformizerUnit_val :
    (((F.canonicalTopologicalData.normalizedAbsUnits (uniformizerUnit F) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      (LocalField.residueCardinality F.Carrier : ℝ)⁻¹ := by
  rw [PadicField.TopologicalData.normalizedAbsUnits_coe,
    ← F.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs]
  have h := abv_uniformizer_zpow (ord_uniformizerUnit F) 1
  rw [zpow_one] at h
  rw [h, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, residueUnit_val, NNReal.coe_natCast,
    zpow_neg, zpow_one]

/-- **The tempered weight of `χ_s`.** At the diagonal uniformizer `ϖ_a`,
`|δ_P^{1/2} χ_s| q^{-(1/2 - ε) c_a} = q ^ (a - m/2 + ε c_a - Re s_{b(a)})`. -/
theorem temperedUnif_parameter_val (ε : ℝ) (s : Fin B.length → ℂ) (a : Fin (m + 1)) :
    (((temperedUnif F ε B (parameterMap F B (parameterPoint F.canonicalTopologicalData s)) a :
        ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      (LocalField.residueCardinality F.Carrier : ℝ) ^
        ((a : ℝ) - (m : ℝ) / 2 + ε * (blockExponent B a : ℝ) - (s (blockIndex B a)).re) := by
  have hq := residueCardinality_pos (F := F.Carrier)
  obtain ⟨⟨b, j⟩, rfl⟩ := B.indexEquiv.surjective a
  change (((temperedUnif F ε B (parameterMap F B (parameterPoint F.canonicalTopologicalData s))
      (B.index b j) : ℝ≥0ˣ) : ℝ≥0) : ℝ) = (LocalField.residueCardinality F.Carrier : ℝ) ^
        (((B.index b j : Fin (m + 1)) : ℝ) - (m : ℝ) / 2 +
          ε * (blockExponent B (B.index b j) : ℝ) - (s (blockIndex B (B.index b j))).re)
  rw [temperedUnif, Units.val_mul, NNReal.coe_mul, omegaUnif, omegaLevi_apply,
    norm_parameterMap_torusLevi, norm_closedHalfCharacter,
    closedRestrictCharacter_torusLevi_mulSingle, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow,
    normalizedAbsUnits_uniformizerUnit_val, blockWeight_val, blockIndex_index,
    blockExponent_index, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_neg_one,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le,
    ← F.canonicalTopologicalData.general_residueCardinality_eq,
    mul_comm (-(s b).re) (Real.log _), ← Real.rpow_def_of_pos hq, ← Real.rpow_add hq,
    ← Real.rpow_add hq]
  congr 1
  have h1 : (sizeBefore B b : ℝ) + B.size b + sizeAfter B b = m + 1 := by
    exact_mod_cast sizeBefore_add_add_sizeAfter B b
  have h2 : (((B.index b j : Fin (m + 1)) : ℕ) : ℝ) = sizeBefore B b + j := by
    exact_mod_cast index_val_eq_sizeBefore_add B b j
  push_cast
  linear_combination (-1 / 2 : ℝ) * h1 - h2

/-! ### Root values and the region -/

/-- The unit `q ^ t`. -/
def slackUnit (t : ℝ) : ℝ≥0ˣ :=
  Units.mk0 ⟨(LocalField.residueCardinality F.Carrier : ℝ) ^ t,
      Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
    (by
      intro h
      have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
      simp only [NNReal.coe_zero] at h'
      exact (Real.rpow_pos_of_pos residueCardinality_pos _).ne' h')

theorem slackUnit_val (t : ℝ) :
    (((slackUnit F t : ℝ≥0ˣ) : ℝ≥0) : ℝ) = (LocalField.residueCardinality F.Carrier : ℝ) ^ t :=
  rfl

theorem one_lt_slackUnit {t : ℝ} (ht : 0 < t) : 1 < (((slackUnit F t : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  rw [slackUnit_val]
  exact Real.one_lt_rpow (one_lt_residueCardinality F) ht

/-- The root value of the tempered comparison character, telescoped. -/
theorem rootValue_temperedBeta (ε : ℝ) (c : ℝ≥0ˣ) (χ : unramifiedCharacters (leviNorms F B))
    {i j : Fin (m + 1)} (hij : i < j) :
    rootValue F.Carrier (sphericalChar (temperedBeta F ε B c χ)) i j =
      temperedUnif F ε B χ i / temperedUnif F ε B χ j * c ^ (j.val - i.val) *
        residueUnit F.Carrier ^ ((j.val : ℤ) - (i.val : ℤ)) := by
  rw [rootValue_sphericalChar _ hij]
  congr 1
  have h1 : ∏ k, (if i < k ∧ k ≤ j then temperedBeta F ε B c χ k else 1) =
      (∏ k, if i < k ∧ k ≤ j then increment (temperedUnif F ε B χ) k else 1)⁻¹ *
        ∏ k, (if i < k ∧ k ≤ j then c else 1) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp [temperedBeta]
  have hfil : (Finset.univ.filter fun k : Fin (m + 1) => i < k ∧ k ≤ j) = Finset.Ioc i j := by
    ext k
    simp [Finset.mem_Ioc]
  rw [h1, prod_increment_Ioc _ hij.le, inv_div, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, hfil, Fin.card_Ioc]

/-- `χ_s` lies in the tempered decay region for `ε = t` and the slack `q^t` as soon as
`t (c_i - c_j + (j - i)) < Re(s_{b(i)} - s_{b(j)})` for every pair of coordinates `i < j`
inverted by the block permutation. -/
theorem parameterMap_mem_temperedRegion_of_lt (t : ℝ) (s : Fin B.length → ℂ)
    (h : ∀ i j : Fin (m + 1), i < j → B.blockPermutation σ⁻¹ j < B.blockPermutation σ⁻¹ i →
      t * ((blockExponent B i : ℝ) - (blockExponent B j : ℝ) + ((j : ℝ) - (i : ℝ))) <
        (s (blockIndex B i)).re - (s (blockIndex B j)).re) :
    parameterMap F B (parameterPoint F.canonicalTopologicalData s) ∈
      temperedRegion F t B σ (slackUnit F t) := by
  have hq := residueCardinality_pos (F := F.Carrier)
  have hq1 := one_lt_residueCardinality F
  intro i j hij hτ
  rw [← Units.val_lt_val, Units.val_one, ← NNReal.coe_lt_coe, NNReal.coe_one,
    rootValue_temperedBeta F B t _ _ hij, Units.val_mul, NNReal.coe_mul, Units.val_mul,
    NNReal.coe_mul, Units.val_div_eq_div_val, NNReal.coe_div, temperedUnif_parameter_val,
    temperedUnif_parameter_val, Units.val_pow_eq_pow_val, NNReal.coe_pow, slackUnit_val,
    Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, residueUnit_val, NNReal.coe_natCast,
    ← Real.rpow_sub hq, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_intCast,
    ← Real.rpow_add hq, ← Real.rpow_add hq]
  refine Real.rpow_lt_one_of_one_lt_of_neg hq1 ?_
  have hk := h i j hij hτ
  have hcast : (((j.val - i.val : ℕ) : ℝ)) = (j : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub (Fin.le_def.mp hij.le)]
  rw [hcast]
  push_cast
  nlinarith

/-- **The strict tempered region.** If `Re(s_k - s_l) > 0` for every inversion `(k, l)` of `σ`,
there is `0 < t ≤ 1/2` such that `χ_s` lies in the tempered decay region for `ε = t` and the
slack `q^t`. -/
theorem exists_mem_temperedRegion (s : Fin B.length → ℂ)
    (hs : ∀ kl ∈ permutationInversions B.length σ, 0 < (s kl.1 - s kl.2).re) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧
      parameterMap F B (parameterPoint F.canonicalTopologicalData s) ∈
        temperedRegion F t B σ (slackUnit F t) := by
  let K : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
    (blockExponent B i : ℝ) - (blockExponent B j : ℝ) + ((j : ℝ) - (i : ℝ))
  let R : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
    (s (blockIndex B i)).re - (s (blockIndex B j)).re
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin (m + 1), i < j →
      B.blockPermutation σ⁻¹ j < B.blockPermutation σ⁻¹ i → t * K i j < R i j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · by_cases hτ : B.blockPermutation σ⁻¹ j < B.blockPermutation σ⁻¹ i
      · have hR : 0 < R i j := by
          have h := hs _ (mem_permutationInversions_blockIndex B σ hij hτ)
          simpa only [R, Complex.sub_re] using h
        have ht : Tendsto (fun t : ℝ => t * K i j) (𝓝 0) (𝓝 0) :=
          (continuous_id.mul continuous_const).tendsto' 0 0 (by simp)
        exact (ht.eventually (eventually_lt_nhds hR)).mono fun t h _ _ => h
      · exact Filter.Eventually.of_forall fun t _ h => absurd h hτ
    · exact Filter.Eventually.of_forall fun t h => absurd h hij
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 / 2 := eventually_lt_nhds (by norm_num)
  obtain ⟨t, ⟨hK, ht2⟩, ht0⟩ :=
    (((hev.and hev2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨t, ht0, ht2.le, parameterMap_mem_temperedRegion_of_lt F B σ t s hK⟩

/-- For fixed `t`, the tempered decay region contains every `χ_s` with `Re(s_k - s_l)` large
on the inversions of `σ`. -/
theorem exists_forall_mem_temperedRegion (t : ℝ) :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ kl ∈ permutationInversions B.length σ, c < (s kl.1 - s kl.2).re) →
        parameterMap F B (parameterPoint F.canonicalTopologicalData s) ∈
          temperedRegion F t B σ (slackUnit F t) := by
  let K : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
    (blockExponent B i : ℝ) - (blockExponent B j : ℝ) + ((j : ℝ) - (i : ℝ))
  refine ⟨∑ i, ∑ j, |t * K i j|, fun s hs => parameterMap_mem_temperedRegion_of_lt F B σ t s
    fun i j hij hτ => ?_⟩
  have h := hs _ (mem_permutationInversions_blockIndex B σ hij hτ)
  rw [Complex.sub_re] at h
  have h1 : t * K i j ≤ |t * K i j| := le_abs_self _
  have h2 : |t * K i j| ≤ ∑ j', |t * K i j'| :=
    Finset.single_le_sum (f := fun j' => |t * K i j'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  have h3 : ∑ j', |t * K i j'| ≤ ∑ i', ∑ j', |t * K i' j'| :=
    Finset.single_le_sum (f := fun i' => ∑ j', |t * K i' j'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact lt_of_le_of_lt (h1.trans (h2.trans h3)) h

end Region

end Langlands.NormalizedIntertwining.TemperedStrict
