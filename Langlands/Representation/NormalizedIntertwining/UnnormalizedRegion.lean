import Langlands.Representation.NormalizedIntertwining.UnnormalizedDecay
import Langlands.Representation.NormalizedIntertwining.UnnormalizedParameters
import Langlands.LocalFactor.UnitaryEuler

/-!
# The convergence region of the unnormalized intertwining integral

The parameter characters `χ_s` with `Re(s_i - s_j)` large for every inversion `(i, j)` of `σ`
lie in the decay region of the spherical majorant. See the paired Markdown.
-/

noncomputable section

open MeasureTheory Topology
open scoped NNReal ENNReal

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Geometric Aubert.General
open Langlands.GeneralLinear.PositiveSpherical Langlands.GeneralLinear.IwasawaMinor
open Langlands.Plancherel

universe uF

section Region

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance regionFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance regionFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance regionFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance regionFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance regionFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance regionGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance regionGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

/-- The chosen uniformizer has host order one. -/
theorem hostOrd_uniformizerUnit :
    F.canonicalTopologicalData.ord ((uniformizerUnit F : F.Carrierˣ) : F.Carrier) = 1 := by
  have h := FML.Padic.ord_eq_host_ord_of_ne_zero F.canonicalTopologicalData
    (LocalField.uniformizer_ne_zero F.Carrier)
  have h1 : FML.ord F.Carrier (LocalField.uniformizer F.Carrier) = 1 :=
    LocalField.ord_uniformizer F.Carrier
  exact WithTop.coe_injective (h.symm.trans h1)

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))

/-- The block determinants of the diagonal uniformizer `ϖ_a`. -/
theorem blockDeterminants_torusLevi_mulSingle (a : Fin (m + 1)) (b : Fin B.length) :
    blockDeterminants F B (torusLevi F B (Pi.mulSingle a (uniformizerUnit F))) b =
      if blockIndex B a = b then uniformizerUnit F else 1 := by
  apply Units.ext
  rw [blockDeterminants_apply, torusLevi_val, Iwasawa.diagonalUnits_val,
    Matrix.submatrix_diagonal _ _ (index_strictMono B b).injective, Matrix.det_diagonal]
  by_cases hb : blockIndex B a = b
  · rw [ite_eq_left hb]
    obtain ⟨⟨i, c⟩, hc⟩ := B.indexEquiv.surjective a
    have hia : B.index i c = a := hc
    have hi : i = b := by
      rw [← hb, ← hia, blockIndex_index]
    subst hi
    rw [Finset.prod_eq_single c]
    · simp only [Function.comp_apply, hia, Pi.mulSingle_eq_same]
    · intro c' _ hc'
      have hne : B.index i c' ≠ a := by
        rw [← hia]
        exact fun h => hc' ((index_strictMono B i).injective h)
      simp only [Function.comp_apply, Pi.mulSingle_eq_of_ne hne, Units.val_one]
    · simp
  · rw [ite_eq_right hb, Units.val_one]
    refine Finset.prod_eq_one fun c _ => ?_
    have hne : B.index b c ≠ a := by
      rintro rfl
      exact hb (blockIndex_index B b c)
    simp only [Function.comp_apply, Pi.mulSingle_eq_of_ne hne, Units.val_one]

/-- `|χ_s(ϖ_a)| = q^{-Re s_{b(a)}}`. -/
theorem norm_parameterMap_torusLevi (s : Fin B.length → ℂ) (a : Fin (m + 1)) :
    ‖(((parameterMap F B (parameterPoint F.canonicalTopologicalData s)).val
        (torusLevi F B (Pi.mulSingle a (uniformizerUnit F))) : ℂˣ) : ℂ)‖ =
      Real.exp (-(s (blockIndex B a)).re *
        Real.log F.canonicalTopologicalData.residueCardinality) := by
  rw [parameterMap_parameterPoint_apply, Units.coe_prod, norm_prod,
    Finset.prod_eq_single (blockIndex B a)]
  · rw [blockDeterminants_torusLevi_mulSingle, ite_eq_left rfl,
      PadicField.TopologicalData.unramifiedCharacter_apply, hostOrd_uniformizerUnit, zpow_one,
      LocalFactor.norm_spectralParameter]
  · intro b _ hb
    rw [blockDeterminants_torusLevi_mulSingle, ite_eq_right (Ne.symm hb),
      PadicField.TopologicalData.unramifiedCharacter_apply, Units.val_one,
      F.canonicalTopologicalData.ord_one, zpow_zero, Units.val_one, norm_one]
  · simp

/-- The root value of the comparison character, telescoped. -/
theorem rootValue_betaChar (E : ℕ) (χ : unramifiedCharacters (leviNorms F B))
    {i j : Fin (m + 1)} (hij : i < j) :
    rootValue F.Carrier (sphericalChar (betaChar F B E χ)) i j =
      omegaUnif F B χ i / omegaUnif F B χ j *
        (residueUnit F.Carrier ^ E * twoUnit) ^ (j.val - i.val) *
          residueUnit F.Carrier ^ ((j.val : ℤ) - (i.val : ℤ)) := by
  rw [rootValue_sphericalChar _ hij]
  congr 1
  have h1 : ∏ k, (if i < k ∧ k ≤ j then betaChar F B E χ k else 1) =
      (∏ k, if i < k ∧ k ≤ j then increment (omegaUnif F B χ) k else 1)⁻¹ *
        ∏ k, (if i < k ∧ k ≤ j then residueUnit F.Carrier ^ E * twoUnit else 1) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp [betaChar]
  have hfil : (Finset.univ.filter fun k : Fin (m + 1) => i < k ∧ k ≤ j) = Finset.Ioc i j := by
    ext k
    simp [Finset.mem_Ioc]
  rw [h1, prod_increment_Ioc _ hij.le, inv_div, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, hfil, Fin.card_Ioc]

/-- A coordinate inversion of `τ = B.blockPermutation σ⁻¹` comes from a block inversion of
`σ`. -/
theorem mem_permutationInversions_blockIndex {i j : Fin (m + 1)} (hij : i < j)
    (hτ : B.blockPermutation σ⁻¹ j < B.blockPermutation σ⁻¹ i) :
    (blockIndex B i, blockIndex B j) ∈ permutationInversions B.length σ := by
  have hr : IsInversionRoot (B.blockPermutation σ⁻¹)
      (B.blockPermutation σ⁻¹ j, B.blockPermutation σ⁻¹ i) := by
    refine ⟨hτ, ?_⟩
    simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using hij
  have h1 := blockIndex_lt_of_isInversionRoot B σ hr
  simp only [blockIndex_blockPermutation_inv'] at h1
  have h2 : blockIndex B i ≤ blockIndex B j := blockIndex_monotone B hij.le
  have h3 : blockIndex B i ≠ blockIndex B j := fun h => by
    rw [h] at h1
    exact lt_irrefl _ h1
  simp only [permutationInversions, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨lt_of_le_of_ne h2 h3, h1⟩

/-- **The convergence region.** There is `c` such that `χ_s` lies in the decay region whenever
`Re(s_k - s_l) > c` for every inversion `(k, l)` of `σ`. -/
theorem exists_forall_mem_decayRegion (E : ℕ) :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ kl ∈ permutationInversions B.length σ, c < (s kl.1 - s kl.2).re) →
        parameterMap F B (parameterPoint F.canonicalTopologicalData s) ∈
          decayRegion F B σ E := by
  set L : ℝ := Real.log (F.canonicalTopologicalData.residueCardinality : ℝ) with hLdef
  have hq : (1 : ℝ) < F.canonicalTopologicalData.residueCardinality := by
    exact_mod_cast F.canonicalTopologicalData.residueCardinality_gt_one
  have hL : 0 < L := Real.log_pos hq
  let ρ : Fin (m + 1) → ℝ := fun a =>
    ‖((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
      (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
      B.generalSemidirectDecomposition.levi_le_normalizer
      (torusLevi F B (Pi.mulSingle a (uniformizerUnit F))) : ℂˣ) : ℂ)‖
  have hρ : ∀ a, 0 < ρ a := fun a => norm_pos_iff.mpr (Units.ne_zero _)
  let K : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
    ((((residueUnit F.Carrier ^ E * twoUnit) ^ (j.val - i.val) *
      residueUnit F.Carrier ^ ((j.val : ℤ) - (i.val : ℤ)) : ℝ≥0ˣ) : ℝ≥0) : ℝ)
  have hK : ∀ i j, 0 < K i j := fun i j => NNReal.coe_pos.mpr (Units.zero_lt _)
  let A : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j => ρ i / ρ j * K i j
  have hA : ∀ i j, 0 < A i j := fun i j => mul_pos (div_pos (hρ i) (hρ j)) (hK i j)
  refine ⟨∑ i, ∑ j, |Real.log (A i j) / L|, fun s hs => ?_⟩
  intro i j hij hτ
  set χs := parameterMap F B (parameterPoint F.canonicalTopologicalData s)
  have hw : ∀ a, (((omegaUnif F B χs a : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      ρ a * Real.exp (-(s (blockIndex B a)).re * L) := by
    intro a
    rw [omegaUnif, omegaLevi_apply, norm_parameterMap_torusLevi]
  have hinv := hs _ (mem_permutationInversions_blockIndex B σ hij hτ)
  simp only [Complex.sub_re] at hinv
  have hterm : Real.log (A i j) / L ≤ ∑ i, ∑ j, |Real.log (A i j) / L| :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j' => |Real.log (A i j') / L|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', |Real.log (A i' j') / L|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  rw [← Units.val_lt_val, Units.val_one, ← NNReal.coe_lt_coe, NNReal.coe_one,
    rootValue_betaChar F B E χs hij, Units.val_mul, NNReal.coe_mul, Units.val_mul, NNReal.coe_mul,
    Units.val_div_eq_div_val, NNReal.coe_div, hw, hw]
  have hval : ρ i * Real.exp (-(s (blockIndex B i)).re * L) /
        (ρ j * Real.exp (-(s (blockIndex B j)).re * L)) *
        ((((residueUnit F.Carrier ^ E * twoUnit) ^ (j.val - i.val) : ℝ≥0ˣ) : ℝ≥0) : ℝ) *
        (((residueUnit F.Carrier ^ ((j.val : ℤ) - (i.val : ℤ)) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      A i j * Real.exp (-((s (blockIndex B i)).re - (s (blockIndex B j)).re) * L) := by
    simp only [A, K, Units.val_mul, NNReal.coe_mul]
    rw [show -((s (blockIndex B i)).re - (s (blockIndex B j)).re) * L =
      -(s (blockIndex B i)).re * L - -(s (blockIndex B j)).re * L by ring, Real.exp_sub]
    field_simp
  rw [hval]
  have hx : Real.log (A i j) / L < (s (blockIndex B i)).re - (s (blockIndex B j)).re :=
    lt_of_le_of_lt hterm hinv
  have hlt : Real.log (A i j) < ((s (blockIndex B i)).re - (s (blockIndex B j)).re) * L := by
    rwa [div_lt_iff₀ hL] at hx
  calc A i j * Real.exp (-((s (blockIndex B i)).re - (s (blockIndex B j)).re) * L) =
        Real.exp (Real.log (A i j) - ((s (blockIndex B i)).re - (s (blockIndex B j)).re) * L) := by
        rw [Real.exp_sub, Real.exp_log (hA i j), neg_mul, Real.exp_neg, div_eq_mul_inv]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

end Region

end Langlands.NormalizedIntertwining.Unnormalized
