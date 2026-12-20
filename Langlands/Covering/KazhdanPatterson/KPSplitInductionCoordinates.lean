import Langlands.Analysis.ProperInductionChart
import Langlands.Covering.KazhdanPatterson.KPFourierLevelModel
import Langlands.Global.ArchimedeanSmoothDifferential

/-! # Smoothing in split archimedean coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Topology
open scoped Classical ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K n)] {X Y E : Type*}
  [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "G" => InfiniteAdelicGL K n
local notation "A" => ArchimedeanMatrix K n

/-- Use the ambient matrix and its inverse to retain properness. -/
def kpInductionFibreCoordinates (b : Y → G) (z : Y) : A × A :=
  ((archimedeanGLCoordinates K n (b z)).val, ((archimedeanGLCoordinates K n (b z))⁻¹).val)

variable {m : Measure (InfiniteAdelicGL K n)} {ν : Measure X} {η : Measure Y}
  {C : CompactInductionCoordinates m ν (η.prod (volume : Measure E))} {b : Y → InfiniteAdelicGL K n} {r : E → ℂ}

/-- Split off real induction variables on the left of the remaining
parabolic element. The weight depends only on these variables. -/
structure KPSplitInductionCoordinates
    (C : CompactInductionCoordinates m ν (η.prod (volume : Measure E))) (b : Y → G) (r : E → ℂ) where
  a : E → G
  zero : a 0 = 1
  smooth : ContDiff ℝ ∞ (fun t => (archimedeanGLCoordinates K n (a t)).val)
  weight : ContDiff ℝ ∞ r
  proper : IsProperMap (fun q : Y × E => a q.2 * b q.1)
  factor : ∀ y z t, C.j (y,z,t) = a t * b z * C.k y
  continuous : Continuous C.k

namespace KPSplitInductionCoordinates

variable (P : KPSplitInductionCoordinates C b r)

include P in
theorem proper_b : IsProperMap b := by
  have h : IsProperMap (fun z : Y => (z,(0 : E))) := by
    refine IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkLeft 0,?_⟩
    have he : range (fun z : Y => (z,(0 : E))) = univ ×ˢ {0} := by simp [Set.prod_singleton]
    rw [he]
    exact isClosed_univ.prod isClosed_singleton
  simpa only [Function.comp_def,P.zero,one_mul] using P.proper.comp h

include P in
theorem proper_fibre : IsProperMap (kpInductionFibreCoordinates b) := by
  have h := (archimedeanGLCoordinates K n).toHomeomorph.isClosedEmbedding.isProperMap.comp P.proper_b
  have h' := (Units.isClosedEmbedding_embedProduct (α := A)).isProperMap.comp h
  exact (IsClosedEmbedding.id.prodMap (MulOpposite.opHomeomorph (M := A)).symm.isClosedEmbedding).isProperMap.comp h'

/-- The split variables supply the two proper maps of a compact induction chart. -/
def chart : ProperInductionChart C (kpInductionFibreCoordinates b) where
  p q := P.a q.2 * b q.1
  proper := P.proper
  factor y q := P.factor y q.1 q.2
  continuous := P.continuous
  fibre := P.proper_fibre

variable [CompactSpace X] [IsFiniteMeasureOnCompacts η]

include P in
/-- The matrix chart of a smooth compact kernel supplies every slice.
Only the values at invertible matrices enter the calculation. -/
theorem nonempty_slice {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (e : ((A × A) × A × A) ≃L[ℝ] U) (f : SmoothCompactKernel K n) :
    Nonempty (SmoothInductionSlice U C (kpInductionFibreCoordinates b) (fun q => r q.2) f.val.val) := by
  let M : G → A := fun g => (archimedeanGLCoordinates K n g).val
  have hM : Continuous M := Units.continuous_val.comp (archimedeanGLCoordinates K n).continuous
  have hm (x y : G) : M (x*y) = M x * M y := by simp only [M,map_mul,Units.val_mul]
  let c : C(X × X,A × A) := ⟨fun d => (M (C.k d.1)⁻¹,M (C.k d.2)),
    (hM.comp (P.continuous.comp continuous_fst).inv).prodMk (hM.comp (P.continuous.comp continuous_snd))⟩
  let T : U × E → A := fun d => (e.symm d.1).2.1 *
    ((M (P.a d.2) * (e.symm d.1).1.1) * (e.symm d.1).2.2)
  have hd : ContDiff ℝ ∞ (fun d : U × E => e.symm d.1) := e.symm.contDiff.comp contDiff_fst
  have hT : ContDiff ℝ ∞ T := hd.snd.fst.mul (((P.smooth.comp contDiff_snd).mul hd.fst.fst).mul hd.snd.snd)
  have hEq (x y z t) : T (e (kpInductionFibreCoordinates b z,c (x,y)),t) = M ((C.k x)⁻¹ * C.j (y,z,t)) := by
    simp only [T,e.symm_apply_apply,P.factor,hm]
    rfl
  let O := range (Units.val : ArchimedeanGL K n → A)
  have hO : IsOpen O := Units.isOpenEmbedding_val.isOpen_range
  refine P.chart.nonempty_slice e c f.property (hO.preimage hT.continuous) ?_
    (fun d => coordinateExtension K n f.val (T d) * r d.2) ?_ ?_
  · rintro ⟨x,y⟩ z t
    rw [mem_preimage,hEq]
    exact mem_range_self _
  · exact ((coordinateExtension_contDiffOn K n f.val).comp hT.contDiffOn (mapsTo_preimage _ _)).mul
      (P.weight.comp contDiff_snd).contDiffOn
  · intro x y z t
    rw [hEq]
    simp only [M,coordinateExtension_apply,ContinuousMulEquiv.symm_apply_apply]

end KPSplitInductionCoordinates

variable [CompactSpace X] [BorelSpace X] [OpensMeasurableSpace Y] [IsFiniteMeasureOnCompacts η]
  [SFinite η] [IsProbabilityMeasure ν] [BorelSpace (InfiniteAdelicGL K n)] [m.IsHaarMeasure]
  {F H D : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [SecondCountableTopologyEither X F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group D]

/-- In split coordinates the only test operator estimate required of the
inducing data is the individual fibre estimate. -/
theorem IsKPRapidAtLevel.of_split (P : KPSplitInductionCoordinates C b r)
    (σ : Y → F →L[ℂ] F) (hn : ∀ z w, ‖σ z w‖ = ‖w‖)
    (hm : ∀ w, AEStronglyMeasurable (fun z => σ z w) η)
    (π : E → G →* H →L[ℂ] H) (hπ : ∀ ξ, IsUnitaryRepresentation (π ξ))
    (τ : E → D →* H →L[ℂ] H) (U : Subgroup D) (J : H →L[ℂ] Lp F 2 ν)
    (R : Lp F 2 ν →L[ℂ] H) (hr : ∀ ξ z, (∀ u : U, τ ξ u z = z) → R (J z) = z)
    (hc : ∀ ξ g (u : U), π ξ g ∘L τ ξ u = τ ξ u ∘L π ξ g)
    (ho : HasKPFourierOrbits η σ m π τ U ν C (fun q => r q.2) J)
    (hs : IsKPFibreSmoothing η (kpInductionFibreCoordinates b) σ) :
    IsKPRapidAtLevel m π hπ τ U := by
  let : FiniteDimensional ℝ A := by infer_instance
  let : FiniteDimensional ℝ (A × A) := by infer_instance
  let W := (A × A) × A × A
  let : FiniteDimensional ℝ W := by unfold W; infer_instance
  let Z := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
  let e : W ≃L[ℝ] Z := ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin.symm)
  let : MeasurableSpace (A × A) := borel _
  let : BorelSpace (A × A) := ⟨rfl⟩
  exact of_fourier η _ σ P.proper_fibre.continuous.measurable hn hm m π hπ τ U ν C _ J R hr hc ho
    (P.nonempty_slice e) hs

end Langlands.KazhdanPatterson
