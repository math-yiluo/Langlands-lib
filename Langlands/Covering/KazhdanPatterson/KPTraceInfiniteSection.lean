import Langlands.Covering.KazhdanPatterson.KPTameWordTrace
import Langlands.Covering.KazhdanPatterson.KPComplexInducingParameters
import Langlands.Covering.KazhdanPatterson.KPComplexReplacementRegularity
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceSmooth
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteSlices

/-! # Splitting the infinite part of the KP trace cover -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

set_option backward.isDefEq.respectTransparency false in
private theorem complexSection [IsTotallyComplex K] :
    letI := C.topology
    letI := C.datum.adelicTopology
    ∃ j : InfiniteAdelicGL K (r+1) →* C.datum.cocycle.Extension, Continuous j ∧
      ∀ a, kpNumberFieldAdelicProjection C.datum (j a) = AdelicGL.ofInfinite K (r+1) a := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  obtain ⟨s, hs⟩ := exists_kpComplexPlaceLiftFamily hζ c C.hc C.ρ C.hJ C.s C.hs C.proj C.hcoeff
  let e (v : NumberField.InfinitePlace K) := kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) (r+1)
  let p : InfiniteAdelicGL K (r+1) →* (NumberField.InfinitePlace K → GeneralLinear (r+1) ℂ) :=
    MonoidHom.pi fun v => (e v).toMonoidHom.comp (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v))
  have hp : Continuous p := by
    apply continuous_pi
    intro v
    have he : Continuous (e v) := by
      apply Units.continuous_map
      exact continuous_matrix fun i k =>
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (IsTotallyComplex.isComplex v)).continuous.comp
            (continuous_apply k |>.comp (continuous_apply i))
    exact he.comp (Continuous.generalLinearGroup_map (continuous_kpInfiniteAdeleEval v))
  refine ⟨(kpAdelicComplexLift C.datum s).comp p,
    (continuous_kpAdelicComplexLift C.levels hs).comp hp, fun a => ?_⟩
  rw [MonoidHom.comp_apply]
  apply kpAdelicGL_ext
  rintro (v|v)
  · rw [kpAdelicGLEval_inl_projection_kpAdelicComplexLift, kpAdelicGLEval_ofInfinite_inl]
  · rw [kpAdelicGLEval_inr_projection_kpAdelicComplexLift (fun v => (hs v).2),
      kpAdelicGLEval_ofInfinite_inr]
    exact (e v).symm_apply_apply _

/-- At degree one the adelic projection itself is invertible. Otherwise
coprimality with two and the primitive root force all places at infinity to
be complex. -/
theorem exists_infiniteSection (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c) :
    letI := C.topology
    letI := C.datum.adelicTopology
    ∃ j : InfiniteAdelicGL K (r+1) →* C.datum.cocycle.Extension, Continuous j ∧
      ∀ a, kpNumberFieldAdelicProjection C.datum (j a) = AdelicGL.ofInfinite K (r+1) a := by
  by_cases hn : 2 < n
  · have : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.mp
      (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hn
        ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec))
    exact C.complexSection
  have h2 := (h1 2 (by decide) (by omega)).1
  have hn1 : n = 1 := by
    have hpos := NeZero.pos n
    by_contra h
    have h' : n = 2 := by omega
    rw [h'] at h2
    exact (by decide : ¬ Nat.Coprime 2 2) h2
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have hi : Function.Injective (kpNumberFieldAdelicProjection C.datum) := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have hp := kpNumberFieldAdelicProjection_ker_pow C.datum
      (fun a => Subtype.ext a.property) x hx
    exact (pow_one x).symm.trans ((congrArg (fun m : ℕ => x ^ m) hn1.symm).trans hp)
  let e := MulEquiv.ofBijective (kpNumberFieldAdelicProjection C.datum)
    ⟨hi, kpNumberFieldAdelicProjection_surjective C.datum⟩
  have he : Continuous e.symm := e.toEquiv.continuous_symm_iff.mpr
    (kpNumberFieldAdelicProjection_isOpenMap C.datum C.levels C.proj)
  exact ⟨e.symm.toMonoidHom.comp (AdelicGL.ofInfinite K (r+1)).toMonoidHom,
    he.comp (AdelicGL.ofInfinite K (r+1)).continuous, fun _ => e.apply_symm_apply _⟩

variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)

/-- A fixed splitting over the infinite part, independent of the measure and tests. -/
def traceInfiniteMap : InfiniteAdelicGL K (r+1) →* C.datum.cocycle.Extension :=
  (C.exists_infiniteSection hr h1).choose

theorem continuous_traceInfiniteMap :
    letI := C.topology
    letI := C.datum.adelicTopology
    Continuous (C.traceInfiniteMap hr h1) := (C.exists_infiniteSection hr h1).choose_spec.1

theorem projection_traceInfiniteMap (a : InfiniteAdelicGL K (r+1)) :
    kpNumberFieldAdelicProjection C.datum (C.traceInfiniteMap hr h1 a) = AdelicGL.ofInfinite K (r+1) a :=
  (C.exists_infiniteSection hr h1).choose_spec.2 a

theorem continuous_infinite_orbit :
    letI := C.topology
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), IsFiniteMeasure ν →
      ∀ x, Continuous fun a => kpL2RightAction ν hν (C.traceInfiniteMap hr h1 a) x := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin x
  exact (continuous_kpL2RightAction_orbit hν
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff C.hTor) C.levels C.proj (Nat.succ_ne_zero _) (fun a => Subtype.ext a.property) x).comp
    (C.continuous_traceInfiniteMap hr h1)

theorem traceInfiniteMap_commute (a : InfiniteAdelicGL K (r+1)) (b : C.datum.cocycle.Extension)
    (hb : AdelicGL.infinite K (r+1) (kpNumberFieldAdelicProjection C.datum b) = 1) :
    Commute (C.traceInfiniteMap hr h1 a) b := by
  apply kpCommute_archimedean_finite C.datum _ b _ hb
  change AdelicGL.finite K (r+1) (kpNumberFieldAdelicProjection C.datum (C.traceInfiniteMap hr h1 a)) = 1
  rw [C.projection_traceInfiniteMap]
  exact Units.ext rfl

end Langlands.KazhdanPatterson.KPTraceCoverData
