import Langlands.Covering.KazhdanPatterson.CoverInducedLocalValue
import Langlands.AllField.Group.GL.BlockModulusHaarProof
import Langlands.Representation.Aubert.General.Conjugation
import Langlands.Covering.KazhdanPatterson.KPCoverInducedCharacterFormulaStatement

/-! # The normalization of induction on the split radical -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.KazhdanPatterson.CoverInduced

open GeneralLinear (BlockShape)
open Aubert.General BaseChange.TwistedLocalDescent
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

section Radical

variable [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
  [LocallyCompactSpace σ.Extension]

/-- Transport conjugation on the split radical to the ordinary Levi action. -/
theorem radical_modulus
    {R : Subgroup σ.Extension} (hR : IsClosed (R : Set σ.Extension))
    (E : B.unipotentRadical F ≃ₜ* R)
    (hE : ∀ u, projection σ (E u).val = u.val.val)
    (m : Subgroup.normalizer (R : Set σ.Extension)) (l : B.Levi F)
    (hm : projection σ m.val = B.leviEmbedding F l) :
    HaarModulus.closedNormalizerCharacter R hR m = (LocalFieldData.ofInstances F).leviModulus B l := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let L := LocalFieldData.ofInstances F
  let : LocallyCompactSpace (B.unipotentRadical F) := L.unipotentRadicalLocallyCompactSpace B
  let : LocallyCompactSpace R := hR.locallyCompactSpace
  let measurableRadical : MeasurableSpace (B.unipotentRadical F) := borel _
  let : MeasurableSpace (B.unipotentRadical F) := measurableRadical
  let borelRadical : BorelSpace (B.unipotentRadical F) := ⟨rfl⟩
  let : BorelSpace (B.unipotentRadical F) := borelRadical
  let : MeasurableSpace R := borel R
  let : BorelSpace R := ⟨rfl⟩
  let α := HaarModulus.normalizerConj R m
  let β := (E.trans α).trans E.symm
  have hβ : (⇑β : B.unipotentRadical F → B.unipotentRadical F) = B.leviAction F l := by
    funext u
    apply Subtype.ext
    apply Subtype.ext
    have he : E (β u) = α (E u) := E.apply_symm_apply _
    have h := congrArg (fun x : R => projection σ x.val) he
    change projection σ (E (β u)).val =
      projection σ (m.val * (E u).val * m.val⁻¹) at h
    rw [hE, map_mul, map_mul, map_inv, hm, hE] at h
    exact h
  apply Units.ext
  change mulEquivHaarChar α = _
  rw [← mulEquivHaarChar_trans_symm E α]
  let μ : Measure (B.unipotentRadical F) := Measure.haar
  let haarRadical : μ.IsHaarMeasure := by
    change (Measure.haar : Measure (B.unipotentRadical F)).IsHaarMeasure
    infer_instance
  let : μ.IsHaarMeasure := haarRadical
  have hscale := mulEquivHaarChar_smul_map μ β
  have hpush : μ.map (B.leviAction F l) = ((L.leviModulus B l : ℝ≥0)⁻¹) • μ :=
    @AllField.glBlockModulusHaar F _ L r B measurableRadical borelRadical μ haarRadical l
  rw [hβ, hpush, smul_smul] at hscale
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds (1 : B.unipotentRadical F)
  have hmass := congrArg (fun ν : Measure (B.unipotentRadical F) => ν K) hscale
  rw [Measure.smul_apply] at hmass
  change ((mulEquivHaarChar β * (L.leviModulus B l : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
    μ K = μ K at hmass
  have he : mulEquivHaarChar β * (L.leviModulus B l : ℝ≥0)⁻¹ = 1 := by
    have he' := (ENNReal.mul_left_inj (μ.measure_pos_of_mem_nhds hKn).ne'
      hKc.measure_lt_top.ne).mp (hmass.trans (one_mul (μ K)).symm)
    exact_mod_cast he'
  have hne : (L.leviModulus B l : ℝ≥0) ≠ 0 := Units.ne_zero _
  apply mul_right_cancel₀ (inv_ne_zero hne)
  rw [he, mul_inv_cancel₀ hne]

end Radical

local notation "T" => kpParabolicTriple σ D hn B

set_option maxHeartbeats 1000000 in
/-- The factor on the covered parabolic is the pullback of the linear half-modulus. -/
theorem half_modulus :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    ∀ p : (T).P, ((T).halfModulus ((T).projection p) : ℂ) =
      ((parabolicHalfModulusNNReal B (subProj (projection σ) (B.parabolic F) p) : ℝ) : ℂ) := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  intro p
  let E : B.unipotentRadical F ≃ₜ* (T).U := (B.unipotentAmbientEquivContinuous F).trans
    ((blockParabolicTriple B).radicalLiftContinuousEquiv (projection σ) (kpRadicalSection σ hn B)
      (projection_kpRadicalSection σ hn B) D.continuous_projection (continuous_kpRadicalSection σ D hn B))
  have hE (u : B.unipotentRadical F) : projection σ (E u).val = u.val.val := by
    change projection σ (kpRadicalSection σ hn B (B.unipotentAmbientEquivContinuous F u)) = _
    rw [projection_kpRadicalSection]
    rfl
  let l := B.leviProjection F (subProj (projection σ) (B.parabolic F) p)
  have he : projection σ ((T).projection p).val = B.leviEmbedding F l := by
    rw [(T).projection_eq_of_inv_mul_mem p _ (kpRadicalFactor_inv_mul_mem σ D hn B p)]
    change projection σ ((kpRadicalSection σ hn B
      (blockUnipotentFactor B ⟨projection σ p, p.property⟩))⁻¹ * p) = _
    rw [map_mul, map_inv, projection_kpRadicalSection, blockUnipotentFactor_val, mul_inv_rev, inv_inv]
    change _ * (projection σ p)⁻¹ * projection σ p = _
    rw [inv_mul_cancel_right]
    rfl
  have hm : (T).modulus ((T).projection p) = (LocalFieldData.ofInstances F).leviModulus B l :=
    radical_modulus σ B (T).closed_U E hE ⟨(T).projection p, (T).normalizes ((T).projection p).property⟩ l he
  rw [(T).halfModulus_apply, hm]
  rfl

end Langlands.KazhdanPatterson.CoverInduced
