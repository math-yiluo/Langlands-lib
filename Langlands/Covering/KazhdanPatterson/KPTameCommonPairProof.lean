import Langlands.Covering.KazhdanPatterson.KPTameCommonPairStatement
import Langlands.Covering.KazhdanPatterson.KPIsotypicComponentUniqueness
import Langlands.Covering.KazhdanPatterson.KPTameLiftParameter

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa _root_.MeasureTheory Correspondence Langlands.Unramified
open Hecke.HeckeAlgebra.Corner

section Generation

-- The construction in KPStandardCosetGeneration, keeping the specified uniformizer.
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) (r : ℕ)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

local notation "ϖ" => F.canonicalTopologicalData.uniformizerUnit
local notation "K" => sphericalOpenSubgroup F r
local notation "D" => doubleCoset K (sphericalOpenSubgroup_isCompact F r) (sphericalHaar F r)

private theorem specified_generation (g : GeneralLinear (r + 1) F.Carrier) :
    D g ∈ Algebra.adjoin ℂ (D '' kpStandardDiagonals r ϖ) := by
  let A := Algebra.adjoin ℂ (D '' kpStandardDiagonals r ϖ)
  let z := standardDiagonal F r (Fin.last (r + 1))
  have hz : z ∈ Subgroup.normalizer ((K).toSubgroup : Set (GeneralLinear (r + 1) F.Carrier)) :=
    Subgroup.center_le_normalizer _ (SphericalGeneration.standardDiagonal_last_mem_center F r)
  have hm : D z⁻¹ ∈ A := by
    apply Algebra.subset_adjoin
    refine ⟨z⁻¹, ?_, rfl⟩
    unfold z
    rw [SphericalGeneration.standardDiagonal_last, diagonalUnits_const_eq_scalar, ← map_inv]
    exact Set.mem_insert _ _
  have hi : D z⁻¹ * D z = 1 := by
    simpa using doubleCoset_mul_mul_of_mem_normalizer K (sphericalOpenSubgroup_isCompact F r)
      (sphericalHaar F r) (Subgroup.inv_mem _ hz) hz 1
  have hle : Algebra.adjoin ℂ (Set.range (standardHeckeElement F r)) ≤ A := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨standardDiagonal F r i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨m, h⟩ := sphericalHeckeGeneration p F r (D g)
  replace h : D z ^ m * D g ∈ A := hle h
  clear hle
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    have h' := A.mul_mem hm h
    rwa [pow_succ', mul_assoc (D z), ← mul_assoc, hi, one_mul] at h'

private theorem specified_data (T : F.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    haveI := T.localField
    IsUniformizingElement (ValuativeRel.valuation F.Carrier) T.uniformizerUnit ∧
    HasKPStandardGenerators F.Carrier r T.uniformizerUnit := by
  rw [T.eq_of_same_padicField F.canonicalTopologicalData]
  exact ⟨uniformizerUnit_isUniformizingElement F, K, sphericalOpenSubgroup_isCompact F r,
    sphericalHaar F r, inferInstance, integralSubgroup_eq_entrywise _, specified_generation F r⟩

end Generation

open Langlands.Global NumberField IsDedekindDomain KTheory Langlands.Automorphic
open GlobalClassFieldTheory.Reciprocity RankTwoMoments KPTraceCoverData

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem scalar_iff {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
    {u v : Eigenvalues 2} {q : ℕ} (hq : 0 < q) {x y : Pair}
    (hx : RankTwoTameScalars E u q x) (hy : RankTwoTameScalars E v q y) :
    (RankTwoMoments.trace x = RankTwoMoments.trace y ∧ det x = det y) ↔ u = v := by
  constructor
  · rintro ⟨ht, hd⟩
    apply eq_of_standardHeckeScalar_eq E
    intro i
    fin_cases i
    · exact (standardHeckeScalar_zero E u).trans (standardHeckeScalar_zero E v).symm
    · exact hx.2.1.trans ((congrArg ((Real.sqrt q : ℂ) * ·) ht).trans hy.2.1.symm)
    · exact hx.2.2.trans (hd.trans hy.2.2.symm)
  · rintro rfl
    have hn : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
    exact ⟨mul_left_cancel₀ hn (hx.2.1.symm.trans hy.2.1), hx.2.2.symm.trans hy.2.2⟩

set_option maxHeartbeats 6000000 in
/-- Use one tame model of the first subspace as the test model for both parameters. -/
theorem kpTameCommonPair : KPTameCommonPairStatement := by
  intro K _ _ n _ hζ C v hv σ j
  let := C.topology
  let := (C.tameSplit v hv).topology
  let : MeasurableSpace σ.Extension := borel _
  intro ν hν hf μ hμ X Y hX hY hx hy T u E x y hx' hy'
  let D := C.tameSplit v hv
  let F := (HeightOneSpectrum.adicAbv K v).Completion
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  have : BorelSpace σ.Extension := ⟨rfl⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).injective
  have hgen : IsUniformizingElement (ValuativeRel.valuation F) T.uniformizerUnit ∧
      HasKPStandardGenerators F 1 T.uniformizerUnit :=
    specified_data (CharZeroLocalField.padicField F) 1 (CharZeroLocalField.topologicalData F)
  have hgcd : Int.gcd (n : ℤ) (((1 + 1 : ℕ) : ℤ) * (1 + 2 * 0) - 1) = 1 := by norm_num
  obtain ⟨V, _, _, τ, ha, hi, his, hline⟩ := C.exists_tameTraceModel v hv ν hν hf X hX
  have hc := C.continuous_twisted_orbit v D ν hν hf
  have hd := hline (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j hc
    (kpLiftOpenSubgroup σ D) (isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv))
    X τ his hx ha.1)
  have hg := (kpTraceIsotypic C v hX τ his hi).2
  have he := (C.tameParameter_eq_iff v hv hgcd hν μ T.uniformizerUnit hgen.1 hgen.2 X hX hx
    τ ha hd hi hg).mpr his
  have hyτ := C.tameParameter_eq_iff v hv hgcd hν μ T.uniformizerUnit hgen.1 hgen.2 Y hY hy
    τ ha hd hi hg
  rw [scalar_iff E (Nat.zero_lt_of_lt T.residueCardinality_gt_one) hx' hy']
  constructor
  · intro h
    exact ⟨V, inferInstance, inferInstance, τ, D, C.isHomeomorph_twisted v D, hi, ha, his,
      hyτ.mp (h.symm.trans he)⟩
  · rintro ⟨W, _, _, π, D', hD, hj, hb, hπ, hπ'⟩
    have hb' : IsAdmissible π := by
      rw [kpLocalTopology_eq hD (C.isHomeomorph_twisted v D)] at hb
      exact hb
    obtain ⟨e⟩ := his.nonempty_equiv hπ ha hb'.1 hi hj
    exact he.trans (hyτ.mpr (hπ'.of_precomp_equiv e)).symm

end Langlands.KazhdanPatterson
