import Langlands.Global.GeneralLinearResidualBlockSwapArchimedeanReduction

/-! # Joint integrability of the block-swap kernel at the infinite places and at `S`

For a section spherical outside a finite set `S` of finite places and a point integral outside
`S`, if the ordinary block-swap kernel is measurable and integrable over the adelic
`(t + 1) × (r + 1)` matrices, then the kernel at `X_∞ + Σ_{v ∈ S} X_v` is integrable jointly in
the archimedean matrix `X_∞` and the local matrices `X_v` at the places of `S`, for the product
of `archimedeanOpenCellHaar` and the local measures `localBlockSwapMeasure`. See the paired
Markdown. -/

noncomputable section

open MeasureTheory NumberField Function
open scoped NNReal ENNReal
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Global.AdelicGroupPoints

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEisenstein CuspidalPairEisenstein.OpenCellExhaustion
open CuspidalPairEisenstein.Oneplace
open CuspidalPairEisenstein.ArchimedeanMeasure (archimedeanPart continuous_archimedeanPart
  archimedeanPart_archimedeanMatrix_add archimedeanMatrix_neg_add_cancel)
open CuspidalPairEisensteinSemilocalNumerator
  (matrixComponent_archimedeanMatrix isOpen_integralOutside)
open Automorphic (CuspidalOperatorRealization)
open FiniteAdelicGL (localIntegral)
open RankinSelbergGlobal (rectangleMeasure)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => r + t + 2
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "MatInf" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)
local notation "LocalMat" v:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)

private local instance : MeasurableSpace Mat := borel Mat
private local instance : BorelSpace Mat := ⟨rfl⟩
private local instance : MeasurableSpace MatInf := borel MatInf
private local instance : BorelSpace MatInf := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : SecondCountableTopology Mat :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → Adeles F))
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : LocallyCompactSpace Mat :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → Adeles F))
private local instance : SecondCountableTopology (InfiniteAdeles F) :=
  infiniteAdeles_secondCountableTopology F
private local instance : SecondCountableTopology MatInf :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : LocallyCompactSpace MatInf :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : (archimedeanOpenCellHaar F r t).IsAddHaarMeasure := by
  unfold archimedeanOpenCellHaar
  infer_instance
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SecondCountableTopology (LocalMat v) :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : LocallyCompactSpace (LocalMat v) :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance

variable (r t) in
/-- The family of components `Z_v` at the places `v ∈ S` of an adelic matrix `Z`. -/
def matrixComponentsAt (S : Finset (FinitePlace F)) (Z : Mat) : Π v : S, LocalMat v.1 :=
  fun v => matrixComponent v.1 Z

theorem continuous_matrixComponentsAt (S : Finset (FinitePlace F)) :
    Continuous (matrixComponentsAt r t (F := F) S) :=
  continuous_pi fun v => continuous_matrixComponent (a := t + 1) (b := r + 1) v.1

/-- **The archimedean image of a restricted Haar measure.** For a Haar measure `μ` on the adelic
`(t + 1) × (r + 1)` matrices, the image of the restriction of `μ` to the matrices integral at
every finite place under the archimedean projection `Y ↦ Y_∞` is a nonzero multiple of
`archimedeanOpenCellHaar`. -/
theorem exists_map_archimedeanPart_restrict_integralOutside (μ : Measure Mat)
    [μ.IsAddHaarMeasure] :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧
      (μ.restrict (integralOutside F r t ∅)).map (archimedeanPart F r t) =
        κ • archimedeanOpenCellHaar F r t := by
  set R := integralOutside F r t ∅ with hRdef
  have h0 : (0 : Mat) ∈ R :=
    (mem_integralOutside_iff r t ∅ 0).2 fun v _ i j => by simp [matrixComponent]
  have hRadd : ∀ (X : MatInf) (Y : Mat), Y ∈ R → archimedeanMatrix F r t X + Y ∈ R := by
    intro X Y hY
    rw [hRdef, mem_integralOutside_iff] at hY ⊢
    intro v hv i j
    rw [CuspidalPairEisensteinSemilocalNumerator.matrixComponent_archimedeanMatrix_add]
    exact hY v hv i j
  have hRint : ∀ Y ∈ R, ∀ i j, (Y i j).2 ∈ integralFiniteAdeles F := by
    intro Y hY i j
    rw [mem_integralFiniteAdeles]
    intro v
    exact (mem_integralOutside_iff r t ∅ Y).1 hY v (by simp) i j
  have hRo : IsOpen R := isOpen_integralOutside ∅
  have hπ : Measurable (archimedeanPart F r t) := continuous_archimedeanPart.measurable
  set ν := (μ.restrict R).map (archimedeanPart F r t) with hν
  have hνinv : ν.IsAddLeftInvariant := by
    refine ⟨fun X₀ => ?_⟩
    ext A hA
    have hA' : MeasurableSet ((fun X => X₀ + X) ⁻¹' A) := measurable_const_add X₀ hA
    rw [Measure.map_apply (measurable_const_add X₀) hA, hν, Measure.map_apply hπ hA,
      Measure.map_apply hπ hA', Measure.restrict_apply (hπ hA'), Measure.restrict_apply (hπ hA)]
    have e : archimedeanPart F r t ⁻¹' ((fun X => X₀ + X) ⁻¹' A) ∩ R =
        (fun Y => archimedeanMatrix F r t X₀ + Y) ⁻¹' (archimedeanPart F r t ⁻¹' A ∩ R) := by
      ext Y
      simp only [Set.mem_inter_iff, Set.mem_preimage, archimedeanPart_archimedeanMatrix_add]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hRadd _ _ h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have h := hRadd (-X₀) _ h2
        rwa [archimedeanMatrix_neg_add_cancel] at h
    rw [e, measure_preimage_add]
  have hνfin : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK => ?_⟩
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    rw [hν, Measure.map_apply hπ hKm, Measure.restrict_apply (hπ hKm)]
    let pairMap : MatInf × Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteAdeles F) → Mat :=
      fun p i j => (p.1 i j, p.2 i j)
    have hpair : Continuous pairMap :=
      continuous_pi fun i => continuous_pi fun j =>
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).prodMk
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
    let W : Set (Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteAdeles F)) :=
      Set.univ.pi fun _ => Set.univ.pi fun _ => (integralFiniteAdeles F : Set (FiniteAdeles F))
    have hW : IsCompact W :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles F
    have hE : IsCompact (pairMap '' (K ×ˢ W)) := (hK.prod hW).image hpair
    refine lt_of_le_of_lt (measure_mono ?_) hE.measure_lt_top
    rintro Y ⟨hY1, hY2⟩
    exact ⟨(archimedeanPart F r t Y, fun i j => (Y i j).2),
      ⟨hY1, fun i _ j _ => hRint Y hY2 i j⟩, rfl⟩
  have heq := Measure.isAddLeftInvariant_eq_smul ν (archimedeanOpenCellHaar F r t)
  refine ⟨Measure.addHaarScalarFactor ν (archimedeanOpenCellHaar F r t), fun hzero => ?_, heq⟩
  have huniv : ν Set.univ = 0 := by
    rw [heq, hzero, zero_smul, Measure.coe_zero, Pi.zero_apply]
  rw [hν, Measure.map_apply hπ MeasurableSet.univ, Measure.restrict_apply (hπ MeasurableSet.univ),
    Set.preimage_univ, Set.univ_inter] at huniv
  exact (hRo.measure_pos μ ⟨0, h0⟩).ne' huniv

/-- For a section spherical outside `S` and a point integral outside `S`, the kernel at
`Σ_{v ∈ S} X_v + Z`, for a matrix `Z` integral at every finite place, is the kernel at the
archimedean matrix of `Z_∞` plus the local matrices `Z_v + X_v` at the places of `S`. -/
theorem blockSwapTwistedKernel_localMatricesHom_add_of_mem
    [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ} {S : Finset (FinitePlace F)}
    (hφ : IsSection T T' φ) (hsph : IsSphericalOutside F r t S φ) (s : ℂ)
    {g : AdelicGL F N} (hg : ∀ w ∉ S, comp F N w g ∈ localIntegral F N w)
    {Z : Mat} (hZ : Z ∈ integralOutside F r t ∅) (X : Π v : S, LocalMat v.1) :
    blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z) =
      blockSwapTwistedKernel φ s g (archimedeanMatrix F r t (archimedeanPart F r t Z) +
        localMatricesHom r t S (matrixComponentsAt r t S Z + X)) := by
  set A := archimedeanMatrix F r t (archimedeanPart F r t Z) with hA
  set ZS : Π v : S, LocalMat v.1 := matrixComponentsAt r t S Z with hZS
  set Z' := Z - A - localMatricesHom r t S ZS with hZ'
  have hZ'1 : ∀ i j, (Z' i j).1 = 0 := by
    intro i j
    change (Z i j).1 - (Z i j).1 - (localMatricesHom r t S ZS i j).1 = 0
    rw [fst_localMatricesHom, sub_self, sub_zero]
  have hZ'S : ∀ v ∈ S, matrixComponent v Z' = 0 := by
    intro v hv
    rw [hZ', matrixComponent_sub, matrixComponent_sub, hA, matrixComponent_archimedeanMatrix,
      matrixComponent_localMatricesHom, dite_eq_left hv, sub_zero, hZS]
    exact sub_self _
  have hZ'int : ∀ v ∉ S, ∀ i j, matrixComponent v Z' i j ∈ v.adicCompletionIntegers F := by
    intro v hv i j
    rw [hZ', matrixComponent_sub, matrixComponent_sub, hA, matrixComponent_archimedeanMatrix,
      matrixComponent_localMatricesHom, dite_eq_right hv, sub_zero, sub_zero]
    exact (mem_integralOutside_iff r t ∅ Z).1 hZ v (by simp) i j
  have hdecomp : localMatricesHom r t S X + Z = (A + localMatricesHom r t S (ZS + X)) + Z' := by
    rw [map_add, hZ']
    abel
  rw [hdecomp, blockSwapTwistedKernel_add_of_integral hφ hsph s hg _ hZ'1 hZ'S hZ'int]

/-- **Joint integrability at the infinite places and at `S`.** For a section spherical outside
`S` and a point `g` integral outside `S`, if the kernel `blockSwapTwistedKernel φ s g` is
measurable and integrable for the rectangular Haar measure, then
`(X_∞, X) ↦ blockSwapTwistedKernel φ s g (archimedeanMatrix X_∞ + Σ_{v ∈ S} X_v)` is integrable
for the product of `archimedeanOpenCellHaar` and the local measures at the places of `S`. -/
theorem integrable_blockSwapTwistedKernel_archimedeanMatrix_add_localMatricesHom
    [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ} {S : Finset (FinitePlace F)}
    (hφ : IsSection T T' φ) (hsph : IsSphericalOutside F r t S φ) (s : ℂ)
    {g : AdelicGL F N} (hg : ∀ w ∉ S, comp F N w g ∈ localIntegral F N w)
    (hm : Measurable (blockSwapTwistedKernel φ s g))
    (hi : Integrable (blockSwapTwistedKernel φ s g) (rectangleMeasure F (t + 1) (r + 1))) :
    Integrable (fun p : MatInf × (Π v : S, LocalMat v.1) =>
        blockSwapTwistedKernel φ s g (archimedeanMatrix F r t p.1 + localMatricesHom r t S p.2))
      ((archimedeanOpenCellHaar F r t).prod
        (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)) := by
  set K := blockSwapTwistedKernel φ s g with hK
  set μ := rectangleMeasure F (t + 1) (r + 1) with hμ
  set U := integralOutside F r t ∅ with hU
  set πS := Measure.pi fun v : S => localBlockSwapMeasure r t v.1 with hπS
  have hUm : MeasurableSet U := measurableSet_integralOutside ∅
  have : (openCellHaar F r t).IsAddHaarMeasure := by
    unfold openCellHaar
    infer_instance
  obtain ⟨c, hc, hrect⟩ : ∃ c : ℝ≥0, 0 < c ∧ μ = c • openCellHaar F r t :=
    ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hμH : μ.IsAddHaarMeasure := by
    rw [hrect]
    exact Measure.IsAddHaarMeasure.nnreal_smul _ hc.ne'
  -- Fubini at the places of `S`
  obtain ⟨hΦ, -⟩ := integral_setIntegral_add_hom μ πS (localMatricesHom r t S)
    (continuous_localMatricesHom S).measurable hUm (measurableSet_integralOutside S)
    (pi_localBlockSwapMeasure_fiber S) hm hi.integrableOn
  have hA : Integrable (fun p : Mat × (Π v : S, LocalMat v.1) =>
      K (localMatricesHom r t S p.2 + p.1)) ((μ.restrict U).prod πS) := by
    have h1 : (μ.restrict U).prod πS = (μ.prod πS).restrict (U ×ˢ Set.univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h1]
    refine (integrable_indicator_iff (hUm.prod MeasurableSet.univ)).mp ?_
    refine hΦ.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p.1 ∈ U
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ U ×ˢ Set.univ from
        ⟨hp, Set.mem_univ _⟩)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ U ×ˢ Set.univ from
        fun h => hp h.1)]
  -- the change of variables `(Z, X) ↦ (Z_∞, Z_S + X)`
  set ZS : Mat → Π v : S, LocalMat v.1 := matrixComponentsAt r t S with hZS
  have hZSm : Measurable ZS := (continuous_matrixComponentsAt S).measurable
  set Ψ : Mat × (Π v : S, LocalMat v.1) → MatInf × (Π v : S, LocalMat v.1) :=
    fun p => (archimedeanPart F r t p.1, ZS p.1 + p.2) with hΨ
  set h : MatInf × (Π v : S, LocalMat v.1) → ℂ :=
    fun p => K (archimedeanMatrix F r t p.1 + localMatricesHom r t S p.2) with hh
  have hhm : Measurable h :=
    hm.comp ((continuous_archimedeanMatrix.measurable.comp measurable_fst).add
      ((continuous_localMatricesHom S).measurable.comp measurable_snd))
  have hAΨ : Integrable (h ∘ Ψ) ((μ.restrict U).prod πS) := by
    have hae : ∀ᵐ p ∂(μ.restrict U).prod πS, p.1 ∈ U :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem hUm)
    refine hA.congr ?_
    filter_upwards [hae] with p hp
    exact blockSwapTwistedKernel_localMatricesHom_add_of_mem hφ hsph s hg hp p.2
  obtain ⟨κ, hκ, hν⟩ := exists_map_archimedeanPart_restrict_integralOutside (r := r) (t := t) μ
  have hΨmp : MeasurePreserving Ψ ((μ.restrict U).prod πS)
      ((κ • archimedeanOpenCellHaar F r t).prod πS) := by
    rw [← hν]
    refine MeasurePreserving.skew_product (f := archimedeanPart F r t)
      (g := fun Z X => ZS Z + X) (continuous_archimedeanPart.measurable.measurePreserving _) ?_ ?_
    · exact (hZSm.comp measurable_fst).add measurable_snd
    · exact Filter.Eventually.of_forall fun Z => map_add_left_eq_self πS (ZS Z)
  have hκint : Integrable h ((κ • archimedeanOpenCellHaar F r t).prod πS) :=
    (hΨmp.integrable_comp hhm.aestronglyMeasurable).mp hAΨ
  rw [Measure.prod_smul_left] at hκint
  have hfin := hκint.smul_measure_nnreal (c := κ⁻¹)
  rwa [smul_smul, inv_mul_cancel₀ hκ, one_smul] at hfin

end Langlands.Global.GeneralLinearResidual
