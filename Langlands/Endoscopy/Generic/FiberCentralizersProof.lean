import Langlands.Endoscopy.Generic.FiberCentralizers
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Recovering transporters and quotient measures from fiber integration -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange
  Hecke.TestFunction
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h

private theorem transporter_mem {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    {ν : Measure H} [ν.IsHaarMeasure] {θ : MulAut G} {ι : H →* G} {V : Set H} {δ : ℝ}
    {P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G}
    (hi : Topology.IsClosedEmbedding ι) (hd : δ ≠ 0) (hf : TwistedFibers ν θ ι V δ P)
    {m n : H} (hm : m ∈ V) (hn : n ∈ V) {x : G} (hx : x⁻¹ * ι m * θ x = ι n) :
    x ∈ Set.range ι := by
  by_contra h
  have ho := hi.isClosed_range.isOpen_compl.preimage (continuous_const.mul continuous_id :
    Continuous fun y : G => x * y)
  obtain ⟨U,hUc,hUo,hU1,hU⟩ := HarmonicAnalysis.exists_compact_clopen
    (ho.mem_nhds (x := (1 : G)) (by simpa using h))
  obtain ⟨W,hWc,hWo,hWn,_⟩ := HarmonicAnalysis.exists_compact_clopen
    (Filter.univ_mem : Set.univ ∈ 𝓝 n)
  let u := characteristic hUo hUc
  let b := characteristic hWo hWc
  have hz := (hf u b).2 x⁻¹ m hm
  have hh (j : H) : u (x⁻¹ * ι j) = 0 := by
    apply Set.indicator_of_notMem
    intro hj
    exact hU hj ⟨j, by simp⟩
  rw [map_inv, inv_inv, hx] at hz
  simp only [hh, zero_mul, integral_zero, mul_zero] at hz
  let K := (ι ⁻¹' U) ∩ ((fun j : H => j⁻¹ * n * j) ⁻¹' W)
  have hc : Continuous fun j : H => j⁻¹ * n * j := by fun_prop
  have hKo : IsOpen K := (hUo.isOpen.preimage hi.continuous).inter (hWo.isOpen.preimage hc)
  have hKc : IsCompact K := (hi.isCompact_preimage hUc).inter_right (hWo.isClosed.preimage hc)
  have hK1 : (1 : H) ∈ K := ⟨by simpa using hU1, by simpa using hWn⟩
  have hpos : (ν.real K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
    (hKo.measure_pos ν ⟨1,hK1⟩).ne' hKc.measure_lt_top.ne).ne'
  have hk : (fun j : H => u (1 * ι j) * b (j⁻¹ * n * j)) = K.indicator (fun _ => (1 : ℂ)) := by
    funext j
    by_cases hu : ι j ∈ U <;> by_cases hw : j⁻¹ * n * j ∈ W <;>
      simp [K, u, b, Set.indicator, hu, hw]
  have hp := (hf u b).2 1 n hn
  rw [map_one, inv_one, one_mul, mul_one, hz, hk, integral_indicator_const _ hKo.measurableSet,
    Complex.real_smul, mul_one] at hp
  exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hd)) hpos hp.symm

/-- A fixed embedding identifies the two centralizers and transports their Haar measures. -/
theorem fiberCentralizers : FiberCentralizersStatement.{g,h} := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ ν _ _ θ ι V δ P hi hfix hd hf m hm
  have ht (n : H) (hn : n ∈ V) (x : G) : x⁻¹ * ι m * θ x = ι n ↔
      ∃ j : H, ι j = x ∧ j⁻¹ * m * j = n := by
    constructor
    · intro hx
      obtain ⟨j,rfl⟩ := transporter_mem hi hd hf hm hn hx
      exact ⟨j,rfl,hi.injective (by simpa only [map_mul, map_inv, hfix] using hx)⟩
    · rintro ⟨j,rfl,rfl⟩
      simp only [map_mul, map_inv, hfix]
  refine ⟨ht, ?_⟩
  let C := twistedCentralizer (MonoidHom.id H) m
  let Z := twistedCentralizer θ.toMonoidHom (ι m)
  let f : C →* Z := (ι.comp C.subtype).codRestrict Z (fun j =>
    (ht m hm (ι j.val)).mpr ⟨j.val,rfl,j.property⟩)
  have hb : Function.Bijective f := by
    constructor
    · exact fun _ _ h => Subtype.ext (hi.injective (congrArg Subtype.val h))
    · intro z
      obtain ⟨j,hj,hc⟩ := (ht m hm z.val).mp z.property
      exact ⟨⟨j,hc⟩,Subtype.ext hj⟩
  let e := MulEquiv.ofBijective f hb
  let a : C ≃ₜ* Z := {
    toMulEquiv := e
    continuous_toFun := (hi.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      apply continuous_induced_rng.mpr
      apply hi.continuous_iff.mpr
      have hid : ι ∘ (Subtype.val ∘ e.symm) = (Subtype.val : Z → G) := by
        funext z
        exact congrArg Subtype.val (e.apply_symm_apply z)
      change Continuous (ι ∘ (Subtype.val ∘ e.symm))
      rw [hid]
      exact continuous_subtype_val }
  refine ⟨a, fun _ => rfl, ?_⟩
  intro μZ _ _
  have hC : IsClosed (C : Set H) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  let _ : LocallyCompactSpace C := hC.locallyCompactSpace
  let _ : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set H)
  let νC := μZ.map a.symm
  have hνC : νC.IsHaarMeasure := a.symm.isHaarMeasure_map μZ
  have hr : νC.IsMulRightInvariant := isMulRightInvariant_map a.symm μZ
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : νC.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨q,hq⟩ := compatibleMeasureExists C hC ν νC
  refine ⟨νC,q,⟨a.continuous.measurable,?_⟩,hνC,hr,hq⟩
  unfold νC
  have ha : Measurable a := a.continuous.measurable
  have hb' : Measurable a.symm := a.symm.continuous.measurable
  have hid : a ∘ a.symm = id := funext a.apply_symm_apply
  rw [Measure.map_map ha hb', hid, Measure.map_id]

end Langlands.Endoscopy.Generic
