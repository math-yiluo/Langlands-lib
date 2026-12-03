import Langlands.AllField.Group.GL.BlockModulusHaarProof
import Langlands.AllField.Representation.Induction.OppositeProductReversalProof
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Representation.Aubert.General.Conjugation
import Langlands.Representation.Induction.ClosedSemidirectDecomposition

/-! # The opposite Haar moduli of a covered standard Levi -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Aubert.General
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

local notation "S" => kpParabolicTriple σ D hn B
local notation "T" => kpOppositeParabolicTriple σ D hn B

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem reverseMatrix_conj_levi (l : B.Levi F) :
    MulAut.conj (B.reverseMatrix F) (B.reverse.leviEmbedding F (fun i => l i.rev)) =
      B.leviEmbedding F l := by
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  change MulAut.conj (B.reverseMatrix F) (B.reverse.leviEmbedding F (fun k => l k.rev))
    (B.index i.rev a) (B.index j.rev b) = B.leviEmbedding F l (B.index i.rev a) (B.index j.rev b)
  rw [B.reverseMatrix_conjugate_entry]
  let l' : B.reverse.Levi F := fun k => l k.rev
  change B.reverse.leviEmbedding F l' (B.reverse.index i a) (B.reverse.index j b) =
    B.leviEmbedding F l (B.index i.rev a) (B.index j.rev b)
  by_cases hij : i = j
  · subst j
    exact (B.reverse.leviEmbedding_apply_same F l' i a b).trans
      (B.leviEmbedding_apply_same F l i.rev a b).symm
  · exact (B.reverse.leviEmbedding_apply_ne F l' a b hij).trans
      (B.leviEmbedding_apply_ne F l a b (Fin.rev_injective.ne hij)).symm

variable [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
  [LocallyCompactSpace σ.Extension]

private theorem coveredRadical_modulus
    {R : Subgroup σ.Extension} (hR : IsClosed (R : Set σ.Extension))
    (E : B.unipotentRadical F ≃ₜ* R) (w : GeneralLinear r F)
    (hE : ∀ u, projection σ (E u).val = (MulAut.conj w) u.val.val)
    (m : Subgroup.normalizer (R : Set σ.Extension)) (l : B.Levi F)
    (hm : projection σ m.val = (MulAut.conj w) (B.leviEmbedding F l)) :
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
    apply (MulAut.conj w).injective
    have he : E (β u) = α (E u) := E.apply_symm_apply _
    have h := congrArg (fun x : R => projection σ x.val) he
    change projection σ (E (β u)).val =
      projection σ (m.val * (E u).val * m.val⁻¹) at h
    rw [hE, map_mul, map_mul, map_inv, hm, hE, ← map_inv, ← map_mul, ← map_mul] at h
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

omit [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
  [LocallyCompactSpace σ.Extension] in
set_option maxHeartbeats 1300000 in
/-- The two split radicals give reciprocal Levi modulus characters. -/
theorem kpOppositeModulus_inverse :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    let h := (T).isSemidirectDecomposition
    ∀ m : (S).M,
      HaarModulus.closedRestrictCharacter (T).U (T).closed_U (T).P h.le_normalizer
        ⟨m, h.levi_le m.property⟩ =
      (HaarModulus.closedRestrictCharacter (S).U (S).closed_U (S).M (S).normalizes m)⁻¹ := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  intro h m
  let s := (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default
  let t := (oppositeBlockUnipotentSplitting B n hn (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default
  let E : B.unipotentRadical F ≃ₜ* (S).U := (B.unipotentAmbientEquivContinuous F).trans
    ((blockParabolicTriple B).radicalLiftContinuousEquiv (projection σ) s.val s.property
      D.continuous_projection (continuous_blockUnipotentSplitting n hn D (projection_surjective σ)
        σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) B))
  let w := B.reverseMatrix F
  have hw (x : GeneralLinear r F) : x ∈ B.reverse.unipotentSubgroup F ↔
      (w⁻¹)⁻¹ * x * w⁻¹ ∈ B.oppositeUnipotentSubgroup F := by
    rw [inv_inv]
    exact (B.reverseMatrix_conj_mem_oppositeUnipotentSubgroup_iff F x).symm
  let E' : B.reverse.unipotentRadical F ≃ₜ* (T).U :=
    ((B.reverse.unipotentAmbientEquivContinuous F).trans (conjugationEquiv w⁻¹ hw)).trans
      ((oppositeBlockParabolicTriple B).radicalLiftContinuousEquiv (projection σ) t.val t.property
        D.continuous_projection (continuous_oppositeBlockUnipotentSplitting B n hn
          (projection_surjective σ) σ.ker_projection_le_center
          (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) D))
  have hE (u : B.unipotentRadical F) :
      projection σ (E u).val = (MulAut.conj 1) u.val.val := by
    change projection σ (s.val (B.unipotentAmbientEquivContinuous F u)) = _
    rw [s.property]
    simp only [MulAut.conj_apply, one_mul, inv_one, mul_one]
    rfl
  have hE' (u : B.reverse.unipotentRadical F) :
      projection σ (E' u).val = (MulAut.conj w) u.val.val := by
    change projection σ (t.val (conjugationEquiv w⁻¹ hw
      (B.reverse.unipotentAmbientEquivContinuous F u))) = _
    rw [t.property, conjugationEquiv_apply, inv_inv] <;> rfl
  let l := (B.leviEquiv F).symm ⟨projection σ m.val, m.property⟩
  have hl : B.leviEmbedding F l = projection σ m.val :=
    congrArg Subtype.val ((B.leviEquiv F).apply_symm_apply _)
  let mUpper : Subgroup.normalizer ((S).U : Set σ.Extension) := ⟨m, (S).normalizes m.property⟩
  let a : (T).P := ⟨m, h.levi_le m.property⟩
  let mLower := Subgroup.inclusion h.le_normalizer a
  have hplus := coveredRadical_modulus σ B (S).closed_U E 1 hE mUpper l
    (by simpa only [MulAut.conj_apply, one_mul, inv_one, mul_one] using hl.symm)
  have hminus := coveredRadical_modulus σ B.reverse (T).closed_U E' w hE' mLower (fun i => l i.rev)
    (by change projection σ m.val = _; rw [reverseMatrix_conj_levi B l, hl])
  change HaarModulus.closedNormalizerCharacter (T).U (T).closed_U mLower =
    (HaarModulus.closedNormalizerCharacter (S).U (S).closed_U mUpper)⁻¹
  rw [hminus, hplus, LocalFieldData.leviModulus_reverse]

omit [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
  [LocallyCompactSpace σ.Extension] in
/-- The normalization factors for induction from the opposite parabolic and
Jacquet restriction along the upper radical cancel the volume scaling. -/
theorem kpOppositeModulus_balance :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    let h := (T).isSemidirectDecomposition
    ∀ m : (S).M,
      ((HaarModulus.closedInverseHalfCharacter (S).U (S).closed_U (S).M (S).normalizes m : ℂˣ) : ℂ) *
      ((HaarModulus.closedHalfCharacter (T).U (T).closed_U (T).P h.le_normalizer
        ⟨m, h.levi_le m.property⟩ : ℂˣ) : ℂ) *
      ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter (S).U (S).closed_U (S).M
        (S).normalizes) m : ℂˣ) : ℂ) = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  intro h m
  let δ := HaarModulus.closedRestrictCharacter (S).U (S).closed_U (S).M (S).normalizes
  let a : (T).P := ⟨m, h.levi_le m.property⟩
  let φ := Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom
  let sqr := Units.map NNReal.sqrtHom.toMonoidHom
  have he : HaarModulus.closedHalfCharacter (T).U (T).closed_U (T).P h.le_normalizer a =
      Jacquet.inverseHalfCharacter δ m := by
    change φ (sqr (HaarModulus.closedRestrictCharacter (T).U (T).closed_U (T).P h.le_normalizer a)) =
      (φ (sqr (δ m)))⁻¹
    rw [kpOppositeModulus_inverse σ D hn B m, map_inv, map_inv]
  change ((Jacquet.inverseHalfCharacter δ m : ℂˣ) : ℂ) *
    ((HaarModulus.closedHalfCharacter (T).U (T).closed_U (T).P h.le_normalizer a : ℂˣ) : ℂ) *
    ((Jacquet.complexCharacter δ m : ℂˣ) : ℂ) = 1
  rw [he, ← pow_two]
  have hs := congrArg (fun z : ℂˣ => (z : ℂ)) (Jacquet.inverseHalfCharacter_sq δ m)
  rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at hs
  rw [hs, inv_mul_cancel₀ (Units.ne_zero _)]

end Langlands.KazhdanPatterson
