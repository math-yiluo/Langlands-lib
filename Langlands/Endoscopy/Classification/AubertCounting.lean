import Langlands.Endoscopy.SimultaneousTransfer.Centralizer
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof
import Langlands.BaseChange.TraceDistributionHaarScaling

/-! # Counting normalization for a finite centralizer quotient -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer MeasureTheory QuotientIntegration
open scoped NNReal ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

namespace Counting
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private theorem scale [Finite (LeftQuotient H)] (hc : IsClosed (H : Set G))
    {dg : Measure G} {dh : Measure H} [dh.IsMulRightInvariant] {ν : Measure (LeftQuotient H)}
    (h : IsCompatible H dg dh ν) : ∃ c : ℝ≥0, c ≠ 0 ∧ c • ν = Measure.count := by
  let := leftQuotient_t2Space H hc
  let q : LeftQuotient H := Quotient.mk _ 1
  have he (z : LeftQuotient H) : ν {z} = ν {q} := by
    obtain ⟨g,rfl⟩ := Quotient.exists_rep z
    have hp := (h.right_invariant g).measure_preimage (measurableSet_singleton (rightTranslate H g q)).nullMeasurableSet
    have hpre : rightTranslate H g ⁻¹' {rightTranslate H g q} = {q} := by
      ext y
      exact (rightTranslate H g).injective.eq_iff
    rw [hpre, show rightTranslate H g q = Quotient.mk _ g by
      simp [q]] at hp
    exact hp.symm
  have h0 : ν {q} ≠ 0 := by
    intro hz
    apply h.nonzero
    exact Measure.ext_of_singleton (fun z => (he z).trans hz)
  have : ν.Regular := h.regular
  have ht := (isCompact_singleton (x := q)).measure_lt_top (μ := ν)
  have hn : (ν {q}).toNNReal ≠ 0 := by
    intro hn
    have e := ENNReal.coe_toNNReal ht.ne
    rw [hn, ENNReal.coe_zero] at e
    exact h0 e.symm
  refine ⟨(ν {q}).toNNReal⁻¹, inv_ne_zero hn, Measure.ext_of_singleton ?_⟩
  intro z
  rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, he z, Measure.count_singleton,
    ENNReal.coe_inv hn, ENNReal.coe_toNNReal ht.ne, ENNReal.inv_mul_cancel h0 ht.ne]

private theorem quotient (H : Subgroup G) (hc : IsClosed (H : Set G))
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant] :
    CompatibleMeasureExists H dg dh := by
  let : LocallyCompactSpace H := hc.locallyCompactSpace
  let _ : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  have : dg.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure dg
  have : dh.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure dh
  exact compatibleMeasureExists H hc dg dh

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [BorelSpace G] in
private theorem right (h : ∀ x y : G, x * y = y * x) (dg : Measure G) [dg.IsMulLeftInvariant] :
    dg.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [show (· * g) = (g * ·) from funext (fun x => h x g)]
    exact map_mul_left_eq_self dg g

/-- Normalize the full group measure relative to the prescribed subgroup measure by counting. -/
theorem exists_count [Finite (LeftQuotient H)] (hc : IsClosed (H : Set G))
    (comm : ∀ x y : G, x * y = y * x) (dh : Measure H) [dh.IsHaarMeasure]
    [dh.IsMulRightInvariant] : ∃ dg : Measure G, dg.IsHaarMeasure ∧
      dg.IsMulRightInvariant ∧ IsCompatible H dg dh Measure.count := by
  let dg : Measure G := Measure.haar
  have : dg.IsHaarMeasure := by unfold dg; infer_instance
  have := right comm dg
  obtain ⟨ν,hν⟩ := quotient H hc dg dh
  obtain ⟨c,hc',e⟩ := scale hc hν
  have h := hν.smul_ambient hc'
  rw [e] at h
  let : NeZero c := ⟨hc'⟩
  exact ⟨c • dg, Measure.IsHaarMeasure.nnreal_smul dg hc', inferInstance, h⟩

variable {Z : Subgroup G}

/-- Quotient measures using the same ambient Haar measure, normalized relative to
one another by counting the cosets of the smaller subgroup in the larger one. -/
structure Pair (dg : Measure G) (le : H ≤ Z) where
  neutral : OrbitMeasure dg H
  full : OrbitMeasure dg Z
  components : Components le neutral full

/-- Extend a chosen Haar measure from a closed subgroup of finite index in an
abelian stabilizer and take both Weil quotients. -/
def ofHaar [Finite (LeftQuotient (H.subgroupOf Z))] (le : H ≤ Z)
    (hc : IsClosed (H : Set G)) (zc : IsClosed (Z : Set G))
    (comm : ∀ x y : Z, x * y = y * x)
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (dh : Measure H) [dh.IsHaarMeasure] : Pair dg le := by
  let _ : LocallyCompactSpace Z := zc.locallyCompactSpace
  let _ : SecondCountableTopology Z := inferInstanceAs (SecondCountableTopology ↥(Z : Set G))
  have hc' : IsClosed (H.subgroupOf Z : Set Z) := hc.preimage continuous_subtype_val
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv le
  let dhz := dh.map e.symm
  have : dhz.IsHaarMeasure := e.symm.isHaarMeasure_map dh
  have : dhz.IsMulRightInvariant := right (fun x y => by
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    exact comm _ _) dhz
  have : dh.IsMulRightInvariant := right (by
    intro x y
    have eq := congrArg (fun a : Z => a.val) (comm ⟨x,le x.property⟩ ⟨y,le y.property⟩)
    exact Subtype.ext eq) dh
  have h := exists_count hc' comm dhz
  let dz := h.choose
  have : dz.IsHaarMeasure := h.choose_spec.1
  have : dz.IsMulRightInvariant := h.choose_spec.2.1
  have m := quotient H hc dg dh
  have n := quotient Z zc dg dz
  refine ⟨⟨hc,dh,m.choose,m.choose_spec⟩, ⟨zc,dz,n.choose,n.choose_spec⟩,
    { dhz := dhz, count := h.choose_spec.2.2, transport := ?_ }⟩
  change MeasurePreserving e dhz dh
  refine ⟨e.continuous.measurable, ?_⟩
  rw [show dhz = dh.map e.symm from rfl, Measure.map_map (show Measurable e from e.continuous.measurable)
    (show Measurable e.symm from e.symm.continuous.measurable),
    show e ∘ e.symm = id from funext e.apply_symm_apply,
    Measure.map_id]

end Counting
end Langlands.Endoscopy.Classification.PrincipalCuts
