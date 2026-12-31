import Langlands.Covering.KazhdanPatterson.KPTraceDistributionBlock
import Langlands.Covering.KazhdanPatterson.KPTraceBlockMass
import Langlands.Covering.KazhdanPatterson.KPCellExponentMatch
import Langlands.Covering.KazhdanPatterson.KPLeviTwistedScalars

/-! # Finite distribution factors relative to the integral box -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6400000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
set_option maxRecDepth 8192

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

open GeneralLinear GeneralLinear.Iwasawa Langlands.Automorphic CompletionPadic
open HarmonicAnalysis HarmonicAnalysis.Distribution
open scoped NNReal

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "B" => fun i => NormalizedTwoCocycle.Extension (C.datum.localCocycle i)
local notation "Y" => KTheory.NumberFieldPlace K


private theorem base_volume {L A : Type} [Group L] [CommGroup A] [Fintype A]
    [TopologicalSpace L] [IsTopologicalGroup L] (σ : CentralTwoCocycle L A)
    (D : LocalSplitData (projection σ)) :
    letI := D.topology
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (ν : Measure σ.Extension) [ν.IsMulLeftInvariant],
    ν.real {x | x.right ∈ D.base} =
      (Fintype.card A : ℝ) * ν.real (D.lift.range : Set σ.Extension) := by
  let := D.topology
  let : MeasurableSpace L := borel _
  have : BorelSpace L := ⟨rfl⟩
  intro _ _ ν _
  have h : D.liftSubgroup D.base = D.lift.range := by
    ext x
    rw [D.mem_liftSubgroup_iff]
    refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
    obtain ⟨a,rfl⟩ := hx
    rw [D.projects]
    exact a.property
  have he := kpMap_liftSubgroup σ D D.base le_rfl ν
  rw [h,measureReal_def, Measure.map_apply D.continuous_projection.measurable
    D.base.isOpen.measurableSet] at he
  exact he

variable {V : Finset (Global.FinitePlace K)}

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "E₀" => fun w : W => CompletionPadic.padicField w.val
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "place₀" => fun w : W => (Sum.inl w.val : KTheory.NumberFieldPlace K)
local notation "ι" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
namespace CorrectedPlaces

section Local
variable {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)}
  {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {δ : ∀ w : {v // v ∉ V}, (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension →*
    rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion}
  (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (w : {v // v ∉ V})
local notation "σ" => (σ₀) w
local notation "Fv" => (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "j" => (ι) w
local notation "D" => C.tameSplit w.val (hv w)
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w.val
local notation "a₀" => (hδ.2.2 w).1.equiv
local notation "j₀" => hδ.embedding C w
local notation "i₀" => (place₀) w
local notation "G" => (σ).Extension
local notation "χ" => kpFinitePlaceCoefficientCharacter hζ w.val C.ε.val C.ε.property
local notation "U₀" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (kpNumberFieldIntegralRings i₀)
local notation "P" => projection (C.datum.localCocycle i₀)

open private model from Langlands.Covering.KazhdanPatterson.KPTraceCorrectedCharacter

open private scale_pos level from Langlands.Covering.KazhdanPatterson.KPTraceLocalDistribution

private theorem unitDistributionMass [MeasurableSpace (Subgroup.center ((B) i₀))]
    (p : Measure (Subgroup.center ((B) i₀))) :
    letI := C.topology
    letI := C.group
    letI := (D).topology
    letI := (D).isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
    letI := (D).t2Space
    letI := (D).locallyCompactSpace
    letI := (D).totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    letI : BorelSpace G := ⟨rfl⟩
    ∀ [T2Space ((B) i₀)] [BorelSpace (Subgroup.center ((B) i₀))] [p.IsHaarMeasure]
      (μ : Measure G) [μ.IsHaarMeasure], ∃ b : ℂ, b ≠ 0 ∧
      b = (μ.real {x | (hδ.coordinate C w x).right ∈ U₀} : ℂ) * kpTraceUnitScale p ((U₀).comap P) ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A),
    C.LocalDistribution i₀ μ (hδ.coordinate C w) hν X.val (C.correctedCoverUnit w.val p a₀) b := by
  let := C.topology
  let := C.group
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro _ _ _ μ _
  let := Fintype.ofFinite (rootsOfUnity n Fv)
  let U := kpLiftOpenSubgroup σ D
  have hU := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let b : ℂ := kpTraceUnitScale p ((U₀).comap P)
  have hb : b ≠ 0 := by
    unfold b
    exact_mod_cast (scale_pos C w p).ne'
  refine ⟨_,kpTraceLevelIndicator_scale_ne_zero (A := rootsOfUnity n Fv) U hU μ b hb,?_,?_⟩
  · have he : {x | (hδ.coordinate C w x).right ∈ U₀} = {x : G | x.right ∈ (D).base} := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hδ.coordinate_apply C w,C.traceLocalEquiv_right]
      have hp : ((hδ.2.2 w).1.equiv x).right = x.right := (hδ.2.2 w).1.preserves.1 x
      rw [hp]
      change _ ↔ x.right ∈ (D).base.toSubgroup
      rw [(C.tameSplit_normalized w.val (hv w)).1]
      rw [show kpNumberFieldIntegralRings i₀ = FML.ringOfIntegers Fv from
        kpNumberFieldIntegralRings_finite_eq w.val]
      rfl
    rw [he, base_volume σ D μ, Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm b]
    rfl
  intro ν hν hfin A X
  obtain ⟨_,hX,x,hx,hne,hfix⟩ := X.property
  obtain ⟨R,_,_,ρ,_,_,_,ha,hi,his,hg,hline⟩ := model C hδ w ν hν hfin X.val hX
  let π : Representation ℂ G R := ρ.comp (a₀).toMonoidHom
  have hd := hline (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j₀
    (hδ.continuous_orbit C w ν hν hfin) U hU X.val π his ⟨x,hx,hne,hfix w⟩ ha.1)
  have hj : (C.datum.localEmbedding i₀).comp (hδ.coordinate C w).toMonoidHom = j₀ :=
    MonoidHom.ext fun y => (congrFun (hδ.embedding_eq C w) y).symm
  refine ⟨R,inferInstance,inferInstance,π,ha,b • kpTraceLevelIndicator (inl σ) (χ).val U hU,
    hi,by rwa [hj],?_,?_⟩
  · intro y
    rw [hδ.coordinate_apply C w, ← C.localCoverChange_apply, correctedCoverUnit,
      Function.comp_apply, MulEquiv.symm_apply_apply]
    change b * kpTraceTailUnit C.datum C.ε.val i₀ (C.traceLocalEquiv w.val y) =
      b * kpTraceLevelIndicator (inl σ) (χ).val U hU y
    rw [kpTraceLevelIndicator_eq _ _ _ _ (χ).property (level C w)]
    rfl
  · rw [map_smul,smul_eq_mul]
    exact congrArg (b * ·) (kpTraceLevelIndicator_distribution (inl σ) (χ).val U hU μ π ha hg hd)

end Local
end CorrectedPlaces

local notation "E" => fun z : V => (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension
local notation "j" => fun z : V => kpFinitePlaceTwistedAdelicEmbedding hζ z.val c C.hc C.ρ C.hJ C.s C.hs
local notation "i₀" => fun w : Global.FinitePlace K => (Sum.inl w : KTheory.NumberFieldPlace K)

namespace CorrectedPlaces
variable {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)}
  {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {δ : ∀ w : {v // v ∉ V}, (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension →*
    rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion}
  (hδ : C.CorrectedPlaces Ω V T₀ hv δ)

private local instance (w : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K w).Completion) :=
  Fintype.ofFinite _


open private prod_extend from Langlands.Covering.KazhdanPatterson.KPTraceDistributionBlock
attribute [local instance] TraceChart.grp TraceChart.top TraceChart.tg TraceChart.t2 TraceChart.lc
  TraceChart.td TraceChart.sc TraceChart.ms TraceChart.bor TraceChart.haar
local notation "I" => fun v : Global.FinitePlace K => GeneralLinearGroup.integralSubgroup (Fin (r+1))
  (kpNumberFieldIntegralRings ((i₀) v))
local notation "P" => fun v : Global.FinitePlace K => projection (C.datum.localCocycle ((i₀) v))

private theorem chartMass
    [∀ z : V, TopologicalSpace ((E) z)] [∀ z, IsTopologicalGroup ((E) z)]
    [∀ z, T2Space ((E) z)] [∀ z, LocallyCompactSpace ((E) z)] [∀ z, TotallyDisconnectedSpace ((E) z)]
    [∀ z, MeasurableSpace ((E) z)] [∀ z, BorelSpace ((E) z)]
    (μ : ∀ z, Measure ((E) z)) [∀ z, (μ z).IsHaarMeasure]
    [∀ i : Y, MeasurableSpace (Subgroup.center ((B) i))]
    (p : ∀ i : Y, Measure (Subgroup.center ((B) i))) (b : V → ℝ≥0) (hb : ∀ z, 0 < b z)
    (β : Global.FinitePlace K → ℂ)
    (hs : ∀ z : V, (b z : ℂ) = ((μ z).real {x | (C.traceLocalEquiv z.val x).right ∈ (I) z.val} : ℂ) * β z.val)
    (hu : ∀ z : W, β z.val = (kpTraceUnitScale (p ((i₀) z.val)) (((I) z.val).comap ((P) z.val)) : ℂ))
    (w : Global.FinitePlace K) :
    letI := C.topology
    letI := C.group
    ∀ [∀ i : Y, BorelSpace (Subgroup.center ((B) i))] [∀ i, (p i).IsHaarMeasure],
    (∀ z : V, IsHomeomorph (C.traceLocalEquiv z.val).symm) →
    ∃ (d : C.TraceChart ((i₀) w)) (a : ℂ), a ≠ 0 ∧
    a = (TraceChart.integralVolume C d : ℂ) * β w ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A)
      (f : ∀ z : V, SchwartzBruhat ((E) z)) (u : ∀ i, (B) i → ℂ),
    (∀ z : V, u ((i₀) z.val) = C.kpTraceSelectedFactor z.val (b z) (f z)) →
    (∀ z : W, u ((i₀) z.val) = C.correctedCoverUnit z.val (p ((i₀) z.val)) (hδ.2.2 z).1.equiv) →
    C.LocalDistribution ((i₀) w) d.μ d.e hν X.val (u ((i₀) w))
      (a * (if hw : w ∈ V then kpIsotypicCharacter (μ ⟨w,hw⟩) hν ((j) ⟨w,hw⟩) X.val (f ⟨w,hw⟩) else 1)) := by
  let := C.topology
  let := C.group
  intro _ _ ht
  obtain ⟨_,_,_,ht₂,hsc,_,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have : T2Space ((B) ((i₀) w)) := ht₂ _
  by_cases hw : w ∈ V
  · let z : V := ⟨w,hw⟩
    have he := ht z
    let e := (C.traceLocalEquiv z.val).symm
    let t : (B) ((i₀) z.val) ≃ₜ* (E) z :=
      ⟨e,he.continuous,e.toEquiv.continuous_symm_iff.mpr he.isOpenMap⟩
    have : SecondCountableTopology ((B) ((i₀) z.val)) := hsc _
    have : SecondCountableTopology ((E) z) := t.symm.toHomeomorph.secondCountableTopology
    let d : C.TraceChart ((i₀) w) :=
      { G := (E) z, μ := μ z, e := C.traceLocalEquiv z.val,
        he := t.symm.isHomeomorph }
    have hn : (b z : ℂ) ≠ 0 := by exact_mod_cast (hb z).ne'
    refine ⟨d,b z,hn,hs z,?_⟩
    intro ν hν _ A X f u h _
    rw [dite_eq_left hw, h z]
    exact C.selectedDistribution z.val (μ z) (b z) (f z) he hν X.property.2.1
  · let z : W := ⟨w,hw⟩
    let D := C.tameSplit z.val (hv z)
    let F := (HeightOneSpectrum.adicAbv K z.val).Completion
    let := D.topology
    have := D.isTopologicalGroup
    have := LocalFieldTopology.generalLinear_t2Space F (r+1)
    have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    have := D.t2Space
    have := D.locallyCompactSpace
    have := D.totallyDisconnectedSpace
    have := localSplit_secondCountableTopology ((σ₀) z) D
    let : MeasurableSpace ((σ₀) z).Extension := borel _
    have : BorelSpace ((σ₀) z).Extension := ⟨rfl⟩
    let d : C.TraceChart ((i₀) w) :=
      { G := ((σ₀) z).Extension, μ := Measure.haar, e := hδ.coordinate C z,
        he := hδ.coordinate_homeo C z }
    obtain ⟨a,ha,he,hd⟩ := hδ.unitDistributionMass C z (p ((i₀) z.val)) Measure.haar
    refine ⟨d,a,ha,he.trans (congrArg (_ * ·) (hu z).symm),?_⟩
    intro ν hν _ A X f u _ h
    rw [dite_eq_right hw,mul_one,h z]
    exact hd hν X

/-- The common multiplier factors as the product of the chart volumes times the product of the prescribed local ratios on the block. -/
def DistributionBlockMassStatement : Prop :=
  ∀ {T : Finset (Global.FinitePlace K)} (_ : T₀ ⊆ T)
    [∀ z : V, TopologicalSpace ((E) z)] [∀ z, IsTopologicalGroup ((E) z)]
    [∀ z, T2Space ((E) z)] [∀ z, LocallyCompactSpace ((E) z)] [∀ z, TotallyDisconnectedSpace ((E) z)]
    [∀ z, MeasurableSpace ((E) z)] [∀ z, BorelSpace ((E) z)]
    (μ : ∀ z, Measure ((E) z)) [∀ z, (μ z).IsHaarMeasure]
    [∀ i : Y, MeasurableSpace (Subgroup.center ((B) i))]
    (p : ∀ i : Y, Measure (Subgroup.center ((B) i))) (b : V → ℝ≥0) (_ : ∀ z, 0 < b z)
    (β : Global.FinitePlace K → ℂ)
    (_ : ∀ z : V, (b z : ℂ) = ((μ z).real {x | (C.traceLocalEquiv z.val x).right ∈ (I) z.val} : ℂ) * β z.val)
    (_ : ∀ z : W, β z.val = (kpTraceUnitScale (p ((i₀) z.val)) (((I) z.val).comap ((P) z.val)) : ℂ)),
    letI := C.topology
    letI := C.group
    ∀ [∀ i : Y, BorelSpace (Subgroup.center ((B) i))] [∀ i, (p i).IsHaarMeasure],
    (∀ z : V, IsHomeomorph (C.traceLocalEquiv z.val).symm) →
    ∃ (l : ℕ) (v : Fin l ↪ Y), (∀ i, v i ∉ kpArchimedeanPlaces K) ∧
      (∀ w ∈ T, Sum.inl w ∈ Set.range v) ∧
    ∃ (d : ∀ i, C.TraceChart (v i)) (a : ℂ), a ≠ 0 ∧
    a = (∏ i, (TraceChart.integralVolume C (d i) : ℂ)) * ∏ w ∈ T, β w ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A)
      (f : ∀ z : V, SchwartzBruhat ((E) z)) (u : ∀ i, (B) i → ℂ),
    (∀ z : V, u ((i₀) z.val) = C.kpTraceSelectedFactor z.val (b z) (f z)) →
    (∀ z : W, u ((i₀) z.val) = C.correctedCoverUnit z.val (p ((i₀) z.val)) (hδ.2.2 z).1.equiv) →
    C.DistributionBlock v d hν X.val u (a * C.isotypicProduct μ hν X.val f)

theorem distributionBlockMass : hδ.DistributionBlockMassStatement C := by
  intro T hT _ _ _ _ _ _ _ μ _ _ p b hb β hs hu
  let := C.topology
  let := C.group
  intro _ _ ht
  choose d a ha using fun w => chartMass C hδ μ p b hb β hs hu w ht
  let e := T.equivFin.symm
  let v : Fin T.card ↪ Y := ⟨fun i => Sum.inl (e i).val,fun _ _ h =>
    e.injective (Subtype.ext (Sum.inl.inj h))⟩
  refine ⟨T.card,v,fun i => inl_notMem_kpArchimedeanPlaces (e i).val,?_,
    fun i => d (e i).val,∏ i, a (e i).val,Finset.prod_ne_zero_iff.mpr (fun i _ => (ha (e i).val).1),?_,?_⟩
  · intro w hw
    obtain ⟨i,hi⟩ := e.surjective ⟨w,hw⟩
    exact ⟨i,congrArg (fun z : T => (i₀) z.val) hi⟩
  · have eq : (∏ w ∈ T, β w) = ∏ i, β (e i).val := by
      rw [Equiv.prod_comp e (fun z : T => β z.val), Finset.prod_coe_sort]
    rw [eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (ha (e i).val).2.1
  intro ν hν _ A X f u h₁ h₂
  let χ := fun z : V => kpIsotypicCharacter (μ z) hν ((j) z) X.val (f z)
  let χ₀ := fun z : T => if hz : z.val ∈ V then χ ⟨z.val,hz⟩ else 1
  refine ⟨fun i => a (e i).val * χ₀ (e i),fun i => (ha (e i).val).2.2 hν X f u h₁ h₂,?_⟩
  rw [Finset.prod_mul_distrib, Equiv.prod_comp e χ₀]
  exact congrArg ((∏ i, a (e i).val) * ·) (prod_extend (hδ.1.trans hT) χ)

end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData
