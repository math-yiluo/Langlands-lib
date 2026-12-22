import Langlands.Covering.KazhdanPatterson.KPTraceFinitePowerMeasure
import Langlands.Covering.KazhdanPatterson.KPTracePlace
import Langlands.Covering.KazhdanPatterson.CenterExponent
import Langlands.Covering.KazhdanPatterson.KPFixedCentreDegreeResidues
import Langlands.Covering.KazhdanPatterson.KPAffineGenericCentral

/-! # Projection of finite central Haar measure -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open MeasureTheory GeneralLinear KTheory
open NormalizedTwoCocycle.Extension (projection inl sectionMap inl_mul_sectionMap)
open scoped ENNReal
attribute [local instance] trivialCoefficientAction

section
variable {G H J : Type} [Group G] [Group H] [Group J]
  [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace J]
  [MeasurableMul G] [MeasurableMul H] [TopologicalSpace J] [IsTopologicalGroup J]
  [BorelSpace J] [SecondCountableTopology J]

theorem kpTrace_map_eq_of_restrict {f : G →* J} {g : H →* J} {μ : Measure G} {ν : Measure H}
    [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant] (hf : Measurable f) (hg : Measurable g)
    (hr : f.range = g.range) {U : Set J} (hu : IsOpen U) (h1 : 1 ∈ U) {a : ℝ≥0∞}
    (h : (μ.map f).restrict U = a • (ν.map g).restrict U) : μ.map f = a • ν.map g := by
  let T : G → Set J := fun x => (fun z => f x * z) ⁻¹' U
  have ht (x) : IsOpen (T x) := hu.preimage (continuous_const.mul continuous_id)
  let S := ⋃ x, T x
  have hs : MeasurableSet S := (isOpen_iUnion ht).measurableSet
  have hm : f ⁻¹' S = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨x⁻¹,show f x⁻¹ * f x ∈ U by simpa using h1⟩
  have hn : g ⁻¹' S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,hx⟩ := show g y ∈ f.range by rw [hr]; exact ⟨y,rfl⟩
    exact Set.mem_iUnion.mpr ⟨x⁻¹, show f x⁻¹ * g y ∈ U by simpa [hx] using h1⟩
  suffices he : (μ.map f).restrict S = (a • ν.map g).restrict S by
    rwa [Measure.restrict_smul,Measure.restrict_map hf hs,Measure.restrict_map hg hs,
      hm,hn,Measure.restrict_univ,Measure.restrict_univ] at he
  obtain ⟨I,hI,hcov⟩ := TopologicalSpace.isOpen_iUnion_countable T ht
  rw [show S = _ from hcov.symm,Measure.restrict_biUnion_congr hI]
  intro x _
  obtain ⟨y,hy⟩ := show f x ∈ g.range by rw [← hr]; exact ⟨x,rfl⟩
  ext1 s hs
  let A := (fun z => (f x)⁻¹ * z) ⁻¹' s
  have hA : MeasurableSet A := (measurable_const.mul measurable_id) hs
  have he := congrArg (fun m : Measure J => m A) h
  rw [Measure.restrict_apply hA,Measure.smul_apply,Measure.restrict_apply hA,
    Measure.map_apply hf (hA.inter hu.measurableSet),Measure.map_apply hg (hA.inter hu.measurableSet)] at he
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,Measure.smul_apply,
    Measure.map_apply hf (hs.inter (ht x).measurableSet),Measure.map_apply hg (hs.inter (ht x).measurableSet)]
  have hμ : f ⁻¹' (s ∩ T x) = (fun z => x * z) ⁻¹' (f ⁻¹' (A ∩ U)) := by
    ext z; simp [A,T]
  have hν : g ⁻¹' (s ∩ T x) = (fun z => y * z) ⁻¹' (g ⁻¹' (A ∩ U)) := by
    ext z; simp [A,T,hy]
  rw [hμ,hν,measure_preimage_mul,measure_preimage_mul]
  exact he
end

namespace KPTracePlace
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)
open scoped KPTracePlace
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
local notation "Z" => Subgroup.center p.E
local notation "A" => rootsOfUnity n p.F
local notation "q" => scalarCenterExponent n (r+1) c
local notation "π₀" => kpCenterScalarProjection p.G (Nat.succ_pos r)

abbrev centralPower := coefficientScalarPower p.G p.H c (fun a : rootsOfUnity n p.F =>
  show a ^ n = 1 from Subtype.ext a.property) p.diagonal

theorem scalarProjection_range : (π₀).range = (powMonoidHom (α := p.Fˣ) q).range := by
  have hp := ((mem_primitiveRoots (NeZero.pos n)).mp p.hζ.choose_spec).isUnit_unit (NeZero.ne n)
  have hc := cover_mem_center_iff_scalarCenterExponent p.G p.H c p.diagonal (Nat.succ_pos r)
    (hilbertNormResiduePairing_skew p.hζ p.hH) n (NeZero.pos n) p.hn
    (fun a => Subtype.ext a.property) (hilbertNormResiduePairing_radical p.hζ p.hH) hp
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨u,hu⟩ := (hc z.val).mp z.property
    refine ⟨u,(scalarEmbedding (R := p.F) (Nat.succ_pos r)).injective ?_⟩
    exact hu.symm.trans (scalar_kpCenterScalarProjection p.G (Nat.succ_pos r) z).symm
  · rintro ⟨u,rfl⟩
    let z : Z := ⟨sectionMap p.G (scalar (u ^ q)),(hc _).mpr ⟨u,rfl⟩⟩
    refine ⟨z,(scalarEmbedding (R := p.F) (Nat.succ_pos r)).injective ?_⟩
    exact scalar_kpCenterScalarProjection p.G (Nat.succ_pos r) z

theorem scalarProjection_centralPower (a : A × p.Fˣ) : π₀ (p.centralPower a) = a.2 ^ n := by
  apply (scalarEmbedding (R := p.F) (Nat.succ_pos r)).injective
  refine (scalar_kpCenterScalarProjection p.G (Nat.succ_pos r) _).trans ?_
  change projection p.G (inl p.G a.1 * scalarPowerLift p.G n a.2) = _
  rw [map_mul,NormalizedTwoCocycle.Extension.projection_inl,one_mul,projection_scalarPowerLift]
  rfl

theorem preimage_nthPowers : (π₀) ⁻¹' ((powMonoidHom (α := p.Fˣ) n).range : Set p.Fˣ) =
    (p.centralPower.range : Set Z) := by
  ext z
  constructor
  · rintro ⟨x,hx⟩
    change x ^ n = π₀ z at hx
    refine ⟨(z.val.left,x),Subtype.ext ?_⟩
    change inl p.G z.val.left * scalarPowerLift p.G n x = z.val
    rw [scalarPowerLift,hx,scalar_kpCenterScalarProjection]
    erw [inl_mul_sectionMap]
  · rintro ⟨a,rfl⟩
    exact ⟨a.2,(p.scalarProjection_centralPower a).symm⟩

/-- On the coefficient and scalar-power subgroup, use counting measure on
coefficients and the prescribed multiplicative measure on scalar parameters. -/
def CoefficientMeasure (μ : Measure p.Fˣ) (ν : Measure Z) : Prop :=
  letI : TopologicalSpace A := ⊥
  letI : MeasurableSpace A := borel _
  ν.restrict (p.centralPower.range : Set Z) = (Measure.count.prod μ).map p.centralPower

open private exists_haar_restrict_range from Langlands.Covering.KazhdanPatterson.KPCoefficientScalarMeasure

theorem exists_coefficientMeasure (μ : Measure p.Fˣ) [μ.IsHaarMeasure] :
    ∃ ν : Measure Z, ν.IsHaarMeasure ∧ p.CoefficientMeasure μ ν := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let : MeasurableSpace A := borel _
  have : BorelSpace A := ⟨rfl⟩
  have : SecondCountableTopology p.E := localSplit_secondCountableTopology p.G p.D
  have : SecondCountableTopology Z := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology p.F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology p.F
  have : SecondCountableTopology p.Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  have := LocalFieldTopology.units_locallyCompactSpace p.F
  have hz : IsClosed (Z : Set p.E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hz.locallyCompactSpace
  have : (Measure.count : Measure A).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ h => Measure.count_apply_lt_top.mpr h.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ h => Measure.count_ne_zero h }
  obtain ⟨_,ho,hp⟩ := kpCoefficientScalarTopology (Nat.succ_pos r) p.hn p.G p.H c
    (fun a => Subtype.ext a.property) p.diagonal p.D
  exact exists_haar_restrict_range p.centralPower ho hp (Measure.count.prod μ)

/-- Projection from the full centre to its scalar coordinate. -/
def FiniteCentreMeasureStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c) (μ : Measure p.Fˣ) [μ.IsHaarMeasure]
    (ν : Measure (Subgroup.center p.E)) [ν.IsHaarMeasure], p.CoefficientMeasure μ ν →
    let d := kpCenterDegree (r+1) n c
    ν.map (kpCenterScalarProjection p.G (Nat.succ_pos r)) =
      ((n : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) / LocalField.residueNormalizedAbsoluteValue p.F (d : p.F))) •
        μ.map (fun x => x ^ (n / d))

theorem project_coefficientMeasure (μ : Measure p.Fˣ) [μ.IsHaarMeasure] (ν : Measure Z)
    [ν.IsHaarMeasure] (h : p.CoefficientMeasure μ ν) :
    let d := kpCenterDegree (r+1) n c
    ν.map (π₀) = ((n : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) /
      LocalField.residueNormalizedAbsoluteValue p.F (d : p.F))) • μ.map (fun x => x ^ q) := by
  intro d
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let : MeasurableSpace A := borel _
  have : BorelSpace A := ⟨rfl⟩
  have : SecondCountableTopology p.F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology p.F
  have : SecondCountableTopology p.Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  have := LocalFieldTopology.units_locallyCompactSpace p.F
  have hπ : Measurable (π₀) := (show Continuous (π₀) from
    continuous_kpCenterScalarProjection p.G p.D (Nat.succ_pos r)).measurable
  have hb : Continuous p.centralPower := (kpCoefficientScalarTopology (Nat.succ_pos r) p.hn p.G p.H c
    (fun a => Subtype.ext a.property) p.diagonal p.D).1
  have ho : IsOpen ((powMonoidHom (α := p.Fˣ) n).range : Set p.Fˣ) :=
    (localFieldUnitPowers n p.hn).isOpen
  have hq : Measurable (powMonoidHom (α := p.Fˣ) q) := (continuous_pow q).measurable
  apply kpTrace_map_eq_of_restrict (ν := μ) hπ hq p.scalarProjection_range ho
    (show 1 ∈ (powMonoidHom (α := p.Fˣ) n).range from Subgroup.one_mem _)
  change ν.restrict (p.centralPower.range : Set Z) = (Measure.count.prod μ).map p.centralPower at h
  rw [Measure.restrict_map hπ ho.measurableSet,p.preimage_nthPowers,h,
    Measure.map_map hπ hb.measurable]
  have he : π₀ ∘ p.centralPower = (fun a : p.Fˣ => a ^ n) ∘ Prod.snd :=
    funext p.scalarProjection_centralPower
  have hn := ((mem_primitiveRoots (NeZero.pos n)).mp p.hζ.choose_spec).card_rootsOfUnity
  have hnq : n = d * q := (Nat.mul_div_cancel' (kpCenterDegree_dvd (r+1) n c)).symm
  rw [he,← Measure.map_map (continuous_pow n).measurable measurable_snd,
    Measure.map_snd_prod,Measure.count_univ,ENat.card_eq_coe_natCard,hn,
    Measure.map_smul _ (continuous_pow n).measurable.aemeasurable,
    kpTraceFinitePowerMeasure (NeZero.pos n) p.hζ hnq μ,smul_smul]
  simp only [ENat.toENNReal_coe]
  rfl

theorem finiteCentreMeasure : FiniteCentreMeasureStatement := by
  intro r n _ c p μ _ ν _ h
  exact p.project_coefficientMeasure μ ν h

end KPTracePlace
end Langlands.KazhdanPatterson
