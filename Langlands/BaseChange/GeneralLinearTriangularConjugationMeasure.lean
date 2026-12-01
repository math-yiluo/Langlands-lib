import Langlands.Analysis.FiniteFiberJacobianPushforward
import Langlands.BaseChange.GeneralLinearTriangularConjugationFibers
import Langlands.BaseChange.GeneralLinearTriangularConjugationJacobian
import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison

/-! # Haar measure estimates for triangular conjugation charts -/

noncomputable section

open MeasureTheory Matrix
open scoped Classical ENat ENNReal NNReal Topology

namespace Langlands.BaseChange

universe u

/-- Pair an invertible upper triangular factor and a conjugator as additive coordinates. -/
private def pairVal {F : Type u} [Field F] {n : ℕ}
    (q : GeneralLinear.upperTriangularSubgroup n F × GeneralLinear n F) :
    upperTriangularSubalgebra F F n × Matrix (Fin n) (Fin n) F :=
  (⟨q.1.val.val, q.1.property⟩, q.2.val)

/-- The triangular conjugation product on additive coordinates. -/
private def conjugationProduct {F : Type u} [Field F] {n : ℕ} (t : GeneralLinear n F)
    (q : upperTriangularSubalgebra F F n × Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  q.1.val * (Ring.inverse q.2 * t.val * q.2)

section Normed

variable {F : Type u} [NontriviallyNormedField F] {n : ℕ}
variable (e : LowerMatrixEntry n ↪ Fin n × Fin n)

local notation "Mat" => Matrix (Fin n) (Fin n) F
local notation "Tri" => upperTriangularSubalgebra F F n
local notation "P" => GeneralLinear.upperTriangularSubgroup n F
local notation "G" => GeneralLinear n F
local notation "E" => (TriangularConjugationIndex e → F)

private theorem continuous_triangularConjugationChartPoint :
    Continuous (fun q : P × G => triangularConjugationChartPoint e q.1 q.2) := by
  have hp : Continuous (fun q : P × G => q.1.val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
  have hk : Continuous (fun q : P × G => q.2.val) := Units.continuous_val.comp continuous_snd
  apply continuous_pi
  rintro (i | j)
  · have heq (q : P × G) : q.1.val.val i.val.1 i.val.2 =
        triangularConjugationChartPoint e q.1 q.2 (Sum.inl i) := by
      have h := triangularConjugationInput_fst e (triangularConjugationChartPoint e q.1 q.2)
        i.val.1 i.val.2
      rw [triangularConjugationChartPoint, LinearEquiv.apply_symm_apply, dite_eq_right i.property] at h
      exact h
    rw [← funext heq]
    exact hp.matrix_elem _ _
  · let ij := triangularConjugationColumnEquiv e j
    have heq (q : P × G) : q.2.val ij.1 ij.2 =
        triangularConjugationChartPoint e q.1 q.2 (Sum.inr j) := by
      have h := triangularConjugationInput_snd e (triangularConjugationChartPoint e q.1 q.2)
        ij.1 ij.2
      rw [triangularConjugationChartPoint, LinearEquiv.apply_symm_apply, Prod.mk.eta,
        show (triangularConjugationColumnEquiv e).symm ij = j from
          (triangularConjugationColumnEquiv e).symm_apply_apply j] at h
      exact h
    rw [← funext heq]
    exact hk.matrix_elem _ _

private theorem continuous_triangularConjugationChartDet (t : G) :
    Continuous (fun q : P × G => (triangularConjugationChartDifferential e t q.1.val q.2).det) := by
  simp_rw [← LinearMap.det_toMatrix']
  apply Continuous.matrix_det
  refine continuous_matrix (fun i j => ?_)
  simp only [LinearMap.toMatrix'_apply, triangularConjugationChartDifferential_apply]
  let A (q : P × G) := (q.2⁻¹ * t * q.2).val
  have hA : Continuous A := Units.continuous_val.comp
    (((continuous_inv.comp continuous_snd).mul_const t).mul continuous_snd)
  let z : E := Pi.single j 1
  let Y := (triangularConjugationInput e z).1.val
  let X (q : P × G) := q.2⁻¹.val * (triangularConjugationInput e z).2
  have hX : Continuous X := (Units.continuous_val.comp
    (continuous_inv.comp continuous_snd)).matrix_mul continuous_const
  have hp : Continuous (fun q : P × G => q.1.val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
  let B (q : P × G) := Y * A q + q.1.val.val * (A q * X q - X q * A q)
  have hB : Continuous B := (continuous_const.matrix_mul hA).add
    (hp.matrix_mul ((hA.matrix_mul hX).sub (hX.matrix_mul hA)))
  change Continuous (fun q => triangularConjugationOutput e
    (B q, fun k => z (Sum.inr (Sum.inr k))) i)
  rcases i with i | i | i
  · simpa only [triangularConjugationOutput_upper] using hB.matrix_elem i.val.1 i.val.2
  · simpa only [triangularConjugationOutput_lower] using hB.matrix_elem i.val.1 i.val.2
  · simpa only [triangularConjugationOutput_complement] using
      (continuous_const : Continuous (fun _ : P × G => z (Sum.inr (Sum.inr i))))

private theorem measurable_triangularConjugationChart
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (t : G) :
    Measurable (triangularConjugationChart e t) := by
  let p (z : E) := (triangularConjugationInput e z).1.val
  let k (z : E) := (triangularConjugationInput e z).2
  have hp : Continuous p := by
    apply continuous_matrix
    intro i j
    simp only [p, triangularConjugationInput_fst]
    split
    · exact continuous_const
    · exact continuous_apply _
  have hk : Continuous k := by
    apply continuous_matrix
    intro i j
    simp only [k, triangularConjugationInput_snd]
    exact continuous_apply _
  let : MeasurableSpace Mat := borel Mat
  have : BorelSpace Mat := ⟨rfl⟩
  have : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  have hInv : Measurable (fun z => Ring.inverse (k z)) := by
    simp_rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hk.matrix_det.measurable.inv).smul hk.matrix_adjugate.measurable
  let A (z : E) := p z * (Ring.inverse (k z) * t.val * k z)
  have hA : Measurable A := hp.measurable.mul ((hInv.mul measurable_const).mul hk.measurable)
  apply Measurable.of_eval
  rintro (i | i | i)
  · change Measurable (fun z => triangularConjugationOutput e
      (A z, fun j => z (Sum.inr (Sum.inr j))) (Sum.inl i))
    simp only [triangularConjugationOutput_upper]
    exact ((continuous_id (X := Mat)).matrix_elem i.val.1 i.val.2).measurable.comp hA
  · change Measurable (fun z => triangularConjugationOutput e
      (A z, fun j => z (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inl i)))
    simp only [triangularConjugationOutput_lower]
    exact ((continuous_id (X := Mat)).matrix_elem i.val.1 i.val.2).measurable.comp hA
  · change Measurable (fun z => triangularConjugationOutput e
      (A z, fun j => z (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inr i)))
    simp only [triangularConjugationOutput_complement]
    exact measurable_pi_apply _

private theorem map_chartPointImage_le [IsUltrametricDist F] [ProperSpace F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (χ : F →*₀ ℝ≥0)
    (hχ : ∀ z : F, z ≠ 0 → ν.map (fun x => z * x) = (χ z)⁻¹ • ν)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ b : ℕ, ∀ (t : G) (U : Set (P × G)), IsCompact U → ∀ c : ℝ≥0∞,
      (∀ q ∈ U, (triangularConjugationChartDifferential e t q.1.val q.2).det ≠ 0 ∧
        (↑((χ (triangularConjugationChartDifferential e t q.1.val q.2).det)⁻¹) : ℝ≥0∞) ≤ c) →
      (μ.restrict ((fun q : P × G => triangularConjugationChartPoint e q.1 q.2) '' U)).map
        (triangularConjugationChart e t) ≤ (c * (b : ℝ≥0∞)) • μ := by
  obtain ⟨b, hb⟩ := exists_card_triangularConjugation_nonsingular_fiber_le (F := F) e
  refine ⟨b, fun t U hU c hderiv => ?_⟩
  let S := (fun q : P × G => triangularConjugationChartPoint e q.1 q.2) '' U
  have hS : MeasurableSet S := (hU.image (continuous_triangularConjugationChartPoint e)).measurableSet
  refine Langlands.Analysis.map_restrict_le_of_strictFDeriv_finite_fibers ν χ hχ μ
    (measurable_triangularConjugationChart e t) hS c b ?_ ?_
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨hd0, hbound⟩ := hderiv q hq
    let D := triangularConjugationChartDifferential e t q.1.val q.2
    let hunit : IsUnit D.det := isUnit_iff_ne_zero.mpr hd0
    let L := (D.equivOfIsUnitDet hunit).toContinuousLinearEquiv
    have hL : L.toLinearEquiv.toLinearMap = D :=
      LinearMap.coe_equivOfIsUnitDet hunit
    refine ⟨L, ?_, ?_⟩
    · have hcont : (L : E →L[F] E) = LinearMap.toContinuousLinearMap D := by
        ext z : 1
        exact congrFun (congrArg (fun M : E →ₗ[F] E => (M : E → E)) hL) z
      rw [hcont]
      exact hasStrictFDerivAt_triangularConjugationChart e t q.2 q.1
    · rwa [hL]
  · intro y
    have hsub : S ⊆ triangularConjugationNonsingularDomain e t := by
      rintro x ⟨q, hq, rfl⟩
      exact ⟨q.1, q.2, rfl, (hderiv q hq).1⟩
    let injectFiber (z : {x : S // triangularConjugationChart e t x.val = y}) :
        {x : triangularConjugationNonsingularDomain e t //
          triangularConjugationChart e t x.val = y} := ⟨⟨z.val.val, hsub z.val.property⟩, z.property⟩
    have hinj : Function.Injective injectFiber := by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun s => s.val.val) h
    exact (ENat.card_le_card_of_injective hinj).trans (hb t y)

private theorem conjugationProduct_input (t : G) (z : E) :
    conjugationProduct t (triangularConjugationInput e z) =
      ((triangularConjugationOutput e).symm (triangularConjugationChart e t z)).1 := by
  rw [triangularConjugationChart, LinearEquiv.symm_apply_apply]
  rfl

private theorem conjugationProduct_eq (t : G) (q : Tri × Mat) :
    conjugationProduct t q = ((triangularConjugationOutput e).symm
      (triangularConjugationChart e t ((triangularConjugationInput e).symm q))).1 := by
  rw [← conjugationProduct_input, LinearEquiv.apply_symm_apply]

section Measure

variable [CompleteSpace F] [IsUltrametricDist F] [ProperSpace F]
  [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (upperTriangularSubalgebra F F n)] [BorelSpace (upperTriangularSubalgebra F F n)]
  [MeasurableSpace (Matrix (Fin n) (Fin n) F)] [BorelSpace (Matrix (Fin n) (Fin n) F)]

omit [CompleteSpace F] [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (upperTriangularSubalgebra F F n)] [BorelSpace (upperTriangularSubalgebra F F n)]
  [MeasurableSpace (Matrix (Fin n) (Fin n) F)] [BorelSpace (Matrix (Fin n) (Fin n) F)] in
private theorem instances_tri_mat [ProperSpace F] :
    IsTopologicalAddGroup (upperTriangularSubalgebra F F n) ∧
      SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  ⟨inferInstanceAs (IsTopologicalAddGroup (upperTriangularSubalgebra F F n).toSubmodule),
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))⟩

private theorem measurable_conjugationProduct (t : G) :
    Measurable (conjugationProduct (F := F) t) := by
  let e : LowerMatrixEntry n ↪ Fin n × Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have := (instances_tri_mat (F := F) (n := n)).1
  have := (instances_tri_mat (F := F) (n := n)).2
  let ιL := (triangularConjugationInput (F := F) e).toContinuousLinearEquiv
  let ωL := (triangularConjugationOutput (F := F) e).toContinuousLinearEquiv
  have h : conjugationProduct (F := F) t =
      Prod.fst ∘ ωL.symm ∘ triangularConjugationChart e t ∘ ιL.symm := by
    funext q
    exact conjugationProduct_eq e t q
  rw [h]
  exact measurable_fst.comp (ωL.symm.continuous.measurable.comp
    ((measurable_triangularConjugationChart e t).comp ιL.symm.continuous.measurable))

private theorem map_restrict_pairVal_le
    (ν : Measure F) [ν.IsAddHaarMeasure] (χ : F →*₀ ℝ≥0)
    (hχ : ∀ z : F, z ≠ 0 → ν.map (fun x => z * x) = (χ z)⁻¹ • ν)
    (μU : Measure Tri) [μU.IsAddHaarMeasure] (μM : Measure Mat) [μM.IsAddHaarMeasure]
    (K : Set G) (hK : IsCompact K) :
    ∃ B : ℝ≥0, ∀ (t : G) (A : Set (P × G)), IsCompact A → A ⊆ Set.univ ×ˢ K →
      ∀ c : ℝ≥0∞,
      (∀ q ∈ A, (triangularConjugationChartDifferential e t q.1.val q.2).det ≠ 0 ∧
        (↑((χ (triangularConjugationChartDifferential e t q.1.val q.2).det)⁻¹) : ℝ≥0∞) ≤ c) →
      ((μU.prod μM).restrict (pairVal '' A)).map (conjugationProduct t) ≤ (c * B) • μM := by
  have := (instances_tri_mat (F := F) (n := n)).1
  have := (instances_tri_mat (F := F) (n := n)).2
  let R := TriangularConjugationComplement e → F
  let ιL : E ≃L[F] Tri × Mat := (triangularConjugationInput e).toContinuousLinearEquiv
  let ωL : (Mat × R) ≃L[F] E := (triangularConjugationOutput e).toContinuousLinearEquiv
  have : SigmaCompactSpace Mat := inferInstanceAs (SigmaCompactSpace (Fin n → Fin n → F))
  have : (μU.prod μM).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μU μM
  let μe : Measure E := (μU.prod μM).map ιL.symm
  have : μe.IsAddHaarMeasure := ιL.symm.isAddHaarMeasure_map _
  obtain ⟨b, hb⟩ := map_chartPointImage_le e ν χ hχ μe
  let μR : Measure R := Measure.addHaar
  have : (μe.map ωL.symm).IsAddHaarMeasure := ωL.symm.isAddHaarMeasure_map _
  have : LocallyCompactSpace Mat := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  let κ : ℝ≥0 := Measure.addHaarScalarFactor (μe.map ωL.symm) (μM.prod μR)
  have hκ : μe.map ωL.symm = κ • (μM.prod μR) := Measure.isAddLeftInvariant_eq_smul _ _
  let retained (k : G) : R := fun i => k.val i.val.1 i.val.2
  have hretained : Continuous retained :=
    continuous_pi fun i => Units.continuous_val.matrix_elem _ _
  let RK : Set R := retained '' K
  have hRK : IsCompact RK := hK.image hretained
  refine ⟨b * κ * (μR RK).toNNReal, fun t A hA hAK c hc => ?_⟩
  let X := (fun q : P × G => triangularConjugationChartPoint e q.1 q.2) '' A
  have hXc : IsCompact X := hA.image (continuous_triangularConjugationChartPoint e)
  let Z : Set E := ωL '' (Set.univ ×ˢ RK)
  have hZ : MeasurableSet Z :=
    (ωL.toHomeomorph.isClosedMap _ (isClosed_univ.prod hRK.isClosed)).measurableSet
  have hpair : Continuous (pairVal (F := F) (n := n)) :=
    (Continuous.subtype_mk (Units.continuous_val.comp
      (continuous_subtype_val.comp continuous_fst)) _).prodMk
      (Units.continuous_val.comp continuous_snd)
  have hW : MeasurableSet (pairVal '' A) := (hA.image hpair).measurableSet
  have hsrc : μU.prod μM = μe.map ιL := by
    rw [Measure.map_map ιL.continuous.measurable ιL.symm.continuous.measurable]
    simp
  have hpoint (q : P × G) : triangularConjugationChartPoint e q.1 q.2 =
      (triangularConjugationInput e).symm (pairVal q) := rfl
  have hset : ιL ⁻¹' (pairVal '' A) = X := by
    ext z
    constructor
    · rintro ⟨q, hq, hqz⟩
      refine ⟨q, hq, ?_⟩
      change triangularConjugationChartPoint e q.1 q.2 = z
      rw [hpoint, hqz]
      exact (triangularConjugationInput e).symm_apply_apply z
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q, hq, ?_⟩
      change pairVal q = triangularConjugationInput e (triangularConjugationChartPoint e q.1 q.2)
      rw [hpoint, LinearEquiv.apply_symm_apply]
  have hfac : conjugationProduct t ∘ ιL =
      (Prod.fst ∘ ωL.symm) ∘ triangularConjugationChart e t := by
    funext z
    exact conjugationProduct_input e t z
  have hmeasChart := measurable_triangularConjugationChart e t
  have hmeasOut : Measurable (Prod.fst ∘ ωL.symm) :=
    measurable_fst.comp ωL.symm.continuous.measurable
  have hsupp : (μe.restrict X).map (triangularConjugationChart e t) =
      ((μe.restrict X).map (triangularConjugationChart e t)).restrict Z := by
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    refine (ae_map_iff hmeasChart.aemeasurable hZ).mpr
      (ae_restrict_of_forall_mem hXc.measurableSet ?_)
    rintro _ ⟨q, hq, rfl⟩
    rw [triangularConjugationChart_at_point]
    exact ⟨(_, retained q.2), ⟨trivial, q.2, (hAK hq).2, rfl⟩, rfl⟩
  have hbound := hb t A hA c hc
  calc ((μU.prod μM).restrict (pairVal '' A)).map (conjugationProduct t)
      = ((μe.restrict X).map (triangularConjugationChart e t)).map (Prod.fst ∘ ωL.symm) := by
        rw [hsrc, Measure.restrict_map ιL.continuous.measurable hW, hset,
          Measure.map_map (measurable_conjugationProduct t) ιL.continuous.measurable, hfac,
          ← Measure.map_map hmeasOut hmeasChart]
    _ ≤ (((c * b) • μe).restrict Z).map (Prod.fst ∘ ωL.symm) := by
        rw [hsupp]
        exact Measure.map_mono (Measure.restrict_mono subset_rfl hbound) hmeasOut
    _ = (c * b) • ((μe.map ωL.symm).restrict (Set.univ ×ˢ RK)).map Prod.fst := by
        have hZ' : ωL.symm ⁻¹' (Set.univ ×ˢ RK) = Z :=
          (ωL.toLinearEquiv.image_eq_preimage_symm _).symm
        rw [Measure.restrict_smul, Measure.map_smul _ hmeasOut.aemeasurable,
          ← Measure.map_map measurable_fst
          ωL.symm.continuous.measurable, Measure.restrict_map ωL.symm.continuous.measurable
          (MeasurableSet.univ.prod hRK.measurableSet), hZ']
    _ = (c * (b * κ * (μR RK).toNNReal : ℝ≥0)) • μM := by
        rw [hκ, Measure.restrict_smul, Measure.map_smul _ measurable_fst.aemeasurable,
          ← Measure.prod_restrict,
          Measure.restrict_univ, Measure.map_fst_prod, Measure.restrict_apply_univ]
        ext s hs
        simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def, ENNReal.coe_mul,
          ENNReal.coe_natCast, ENNReal.coe_toNNReal hRK.measure_lt_top.ne]
        ring

end Measure

end Normed

/-- On compact sets of torus parameters, invertible upper triangular factors and
conjugators, the pushforward of additive Haar measure on raw triangular and matrix
coordinates under `(p, k) ↦ p k⁻¹ t k` is at most a uniform constant times
`|D(t)|^{-1/2}` times additive Haar measure on matrices, for every regular `t`. -/
def GeneralLinearTriangularConjugationMeasureStatement.{v} : Prop :=
  ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (T : WeylTorus F n)
    [MeasurableSpace (upperTriangularSubalgebra F F n)]
    [BorelSpace (upperTriangularSubalgebra F F n)]
    [MeasurableSpace (Matrix (Fin n) (Fin n) F)] [BorelSpace (Matrix (Fin n) (Fin n) F)]
    (μU : Measure (upperTriangularSubalgebra F F n)) [μU.IsAddHaarMeasure]
    (μM : Measure (Matrix (Fin n) (Fin n) F)) [μM.IsAddHaarMeasure]
    (S : Set T.val) (U : Set (GeneralLinear.upperTriangularSubgroup n F))
    (K : Set (GeneralLinear n F)), IsCompact S → IsCompact U → IsCompact K →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, weylDiscriminant t.val ≠ 0 →
      ((μU.prod μM).restrict
          ((fun q : GeneralLinear.upperTriangularSubgroup n F × GeneralLinear n F =>
            ((⟨q.1.val.val, q.1.property⟩ : upperTriangularSubalgebra F F n), q.2.val)) ''
            (U ×ˢ K))).map
        (fun q : upperTriangularSubalgebra F F n × Matrix (Fin n) (Fin n) F =>
          q.1.val * (Ring.inverse q.2 * t.val.val * q.2)) ≤
      ENNReal.ofReal (C / Real.sqrt
        (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant t.val))) • μM

theorem generalLinearTriangularConjugationMeasure :
    GeneralLinearTriangularConjugationMeasureStatement.{u} := by
  intro F _ _ _ _ n T _ _ _ _ μU _ μM _ S U K hS hU hK
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  have : CompleteSpace F := LocalGalois.localNormedField_complete F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let a := LocalField.residueNormalizedAbsoluteValue F
  have ha : Continuous a := Plancherel.continuous_residueNormalizedAbsoluteValue F
  let χ : F →*₀ ℝ≥0 :=
    { toFun := fun x => ⟨a x, a.nonneg x⟩
      map_zero' := NNReal.eq (map_zero a)
      map_one' := NNReal.eq (map_one a)
      map_mul' := fun x y => NNReal.eq (map_mul a x y) }
  have hχa (x : F) : (χ x : ℝ) = a x := rfl
  let ν : Measure F := Measure.addHaar
  have hχ : ∀ z : F, z ≠ 0 → ν.map (fun x => z * x) = (χ z)⁻¹ • ν := by
    intro z hz
    have h := HarmonicAnalysis.map_mul_left_addHaar ν (Units.mk0 z hz)
    have habs := HarmonicAnalysis.LinearHaarScaling.Internal.absE_units (Units.mk0 z hz)
    have hcmp := (HarmonicAnalysis.haarAbsoluteValueComparison F).1 z
    rw [Units.val_mk0] at h habs
    have hchar : distribHaarChar F (Units.mk0 z hz) = χ z := by
      apply NNReal.eq
      rw [hχa, ← hcmp, habs, ENNReal.coe_toReal]
    rw [h, hchar]
  choose B hB using fun e : LowerMatrixEntry n ↪ Fin n × Fin n =>
    map_restrict_pairVal_le e ν χ hχ μU μM K hK
  obtain ⟨C₀, hC₀, hJ⟩ := generalLinearTriangularConjugationJacobian F n T S U K hS hU hK
  let Bs : ℝ≥0 := ∑ e, B e
  refine ⟨C₀ * Bs, mul_nonneg hC₀.le Bs.coe_nonneg, fun t ht hD => ?_⟩
  let d := Real.sqrt (a (weylDiscriminant t.val))
  have hd : 0 < d := Real.sqrt_pos.mpr (a.pos hD)
  let A (e : LowerMatrixEntry n ↪ Fin n × Fin n) :
      Set (GeneralLinear.upperTriangularSubgroup n F × GeneralLinear n F) :=
    (U ×ˢ K) ∩ {q | d ≤ C₀ * a (triangularConjugationChartDifferential e t.val q.1.val q.2).det}
  have hAc (e) : IsCompact (A e) :=
    (hU.prod hK).inter_right (isClosed_le continuous_const
      (continuous_const.mul (ha.comp (continuous_triangularConjugationChartDet e t.val))))
  have hAK (e) : A e ⊆ Set.univ ×ˢ K := fun q hq => ⟨trivial, hq.1.2⟩
  have hderiv (e) : ∀ q ∈ A e,
      (triangularConjugationChartDifferential e t.val q.1.val q.2).det ≠ 0 ∧
        (↑((χ (triangularConjugationChartDifferential e t.val q.1.val q.2).det)⁻¹) : ℝ≥0∞) ≤
          ENNReal.ofReal (C₀ / d) := by
    intro q hq
    set D := (triangularConjugationChartDifferential e t.val q.1.val q.2).det
    have h2 : d ≤ C₀ * a D := hq.2
    have hpos : 0 < a D := by
      by_contra hneg
      have h0 : a D = 0 := le_antisymm (not_lt.mp hneg) (a.nonneg D)
      rw [h0, mul_zero] at h2
      exact absurd hd (not_lt.mpr h2)
    refine ⟨fun h0 => by simp [h0] at hpos, ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, hχa]
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div, div_le_div_iff₀ hpos hd, one_mul]
    exact h2
  have hcover : U ×ˢ K ⊆ ⋃ e, A e := by
    intro q hq
    obtain ⟨e, he⟩ := hJ t ht q.1 hq.1 q.2 hq.2
    exact Set.mem_iUnion.mpr ⟨e, hq, he⟩
  have hf : Measurable (conjugationProduct (F := F) t.val) := measurable_conjugationProduct t.val
  change ((μU.prod μM).restrict (pairVal '' (U ×ˢ K))).map (conjugationProduct t.val) ≤ _
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs)]
  calc (μU.prod μM) (conjugationProduct t.val ⁻¹' s ∩ pairVal '' (U ×ˢ K))
      ≤ (μU.prod μM) (⋃ e, conjugationProduct t.val ⁻¹' s ∩ pairVal '' A e) := by
        apply measure_mono
        rw [← Set.inter_iUnion, ← Set.image_iUnion]
        exact Set.inter_subset_inter_right _ (Set.image_mono hcover)
    _ ≤ ∑ e, (μU.prod μM) (conjugationProduct t.val ⁻¹' s ∩ pairVal '' A e) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ e, (ENNReal.ofReal (C₀ / d) * B e) * μM s := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h := hB e t.val (A e) (hAc e) (hAK e) _ (hderiv e) s
        rwa [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), Measure.smul_apply,
          smul_eq_mul] at h
    _ = (ENNReal.ofReal (C₀ * Bs / d) • μM) s := by
        rw [Measure.smul_apply, smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
          mul_div_right_comm, ENNReal.ofReal_mul (div_nonneg hC₀.le hd.le),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofNNReal_finsetSum]

end Langlands.BaseChange
