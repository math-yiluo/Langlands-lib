import Langlands.Endoscopy.Real.ProductRealRotationTraceOpen
import Langlands.Endoscopy.Real.ProductRealRotationTraceProducts

/-! # Pointwise tests on the locus of simple squares -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open Filter SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {X : F.OrientedClasses.{u,v,w} μ φ} {U V : UnitaryLift α X.out.val}
  {S : Set R.zeroGroup} {c : R.zeroGroup → ℂ}
namespace RotationModel
open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin
variable {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
  {Y : FullSigns hn φ C} (ρ : RowExtensions.{u,v,w} F μ Y z)
  {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n)) (o : Nonempty (OrderedPresentation hn φ))
  (hs : Function.Bijective (fun X : F.OrientedClasses.{u,v,w} μ φ => supportSigns hn z X))
  (hind : LinearIndependent ℝ F.form) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hP : R.IsCartanPositiveSystem 𝔥 P) [μ.IsOpenPosMeasure]
  (h₀ : C.weight (chamberOrder hn none) = 0)

local notation "L" => M.regularLocus E hm hm'
local notation "δ" => M.negativeCoset E hm hm'

/-- Regular elliptic points admitting simple coordinates that stay simple after squaring. -/
def squareLocus (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) : Set R.zeroGroup :=
  {g | ∃ a, RegularCoordinates (M.negativeCoset E hm hm' g).val a ∧ a.2 ∈ squareSimpleCoordinates m}

local notation "D" => M.squareLocus E hm hm'

omit [PreconnectedSpace (R.cartanSubgroup 𝔥)] [μ.IsOpenPosMeasure] in
theorem squareLocus_subset : D ⊆ L := by
  rintro g ⟨a,ha,_⟩
  exact exists_regularCoordinates_iff.mp ⟨a,ha⟩

omit [PreconnectedSpace (R.cartanSubgroup 𝔥)] [μ.IsOpenPosMeasure] in
theorem regularLocus_subset_closure_squareLocus : L ⊆ closure D := by
  rintro g ⟨t,j,J,u,hu,hs⟩
  let f (v : CompactElliptic m) : NegativeCoset m d := ⟨j.rotate v * J.realMirror,by
    rw [J.det_realizes ((J.realizes_iff_realMirror _ v).mpr rfl)]; rfl⟩
  have hf : Continuous f := (j.continuous_rotate.mul continuous_const).subtype_mk _
  have he : (δ).symm (f u) = g := by
    apply (δ).injective
    rw [(δ).apply_symm_apply]
    exact Subtype.ext ((J.realizes_iff_realMirror _ u).mp hu).symm
  apply mem_closure_iff.mpr
  intro W ho hg
  let V := ((δ).symm ∘ f) ⁻¹' W ∩ simpleCoordinates m
  have hV : IsOpen V := (ho.preimage ((δ).symm.continuous.comp hf)).inter
    (isOpen_simpleCoordinates _)
  obtain ⟨v,⟨hv,hv'⟩,hsq⟩ := (dense_squareSimpleCoordinates m).inter_open_nonempty V hV
    ⟨u,show (δ).symm (f u) ∈ W by rwa [he],hs⟩
  refine ⟨(δ).symm (f v),hv,(t,v),?_,hsq⟩
  rw [(δ).apply_symm_apply]
  exact ⟨⟨j,J,(J.realizes_iff_realMirror _ _).mpr rfl⟩,hv'⟩

include hind hP in
theorem isOpen_squareLocus : IsOpen D := by
  let U := {v : simpleCoordinates m | v.val ∈ squareSimpleCoordinates m}
  have hU : IsOpen U := (isOpen_squareSimpleCoordinates m).preimage continuous_subtype_val
  have he : D = (δ) ⁻¹' (⋃ t, regularPatch d t U) := by
    ext g
    rw [Set.mem_preimage,Set.mem_iUnion]
    constructor
    · rintro ⟨⟨t,u⟩,h,h'⟩
      exact ⟨t,⟨u,h.2⟩,h',h⟩
    · rintro ⟨t,v,hv,h⟩
      exact ⟨(t,v.val),h,hv⟩
  rw [he]
  exact (isOpen_iUnion fun t => M.isOpen_regularPatch hm hm' hind hP t hU).preimage (δ).continuous

include hind hP in
theorem traceRestriction_iff_eqOn_squareLocus (ha : HasTraceRestriction X U L c)
    (hc' : ContinuousOn c L) {b : R.zeroGroup → ℂ} (hb : ContinuousOn b L) :
    HasTraceRestriction X U L b ↔ Set.EqOn c b D := by
  constructor
  · intro h
    have he := ha.ae_eq (connectedRealPointsInnerType A G R hc) h
    exact (Measure.eqOn_open_of_ae_eq he (M.isOpen_regularLocus E hm hm' hind hP) hc' hb).mono
      (M.squareLocus_subset E hm hm')
  · intro h
    have he := h.of_subset_closure hc' hb (M.squareLocus_subset E hm hm')
      (M.regularLocus_subset_closure_squareLocus E hm hm')
    exact ha.congr ((ae_restrict_mem (M.measurableSet_regularLocus E hm hm')).mono fun _ h => he h)

omit [PreconnectedSpace (R.cartanSubgroup 𝔥)] [μ.IsOpenPosMeasure] in
theorem eqOn_squareLocus_iff {b : EvenOrthogonal.Half m → ℕ} (hb : b none = 0) (y : PairSigns m)
    (a : R.zeroGroup → ℂ) : Set.EqOn a (M.regularSlice E hm hm' b y) D ↔
      ∀ g t u, RegularCoordinates (δ g).val (t,u) → u ∈ squareSimpleCoordinates m →
        a g = twistedEntry t b u y := by
  constructor
  · intro h g t u hu hs
    have he := h (show g ∈ D from ⟨(t,u),hu,hs⟩)
    rw [regularSlice,regularEntry_eq hb y hu] at he
    exact he
  · rintro h g ⟨⟨t,u⟩,hu,hs⟩
    rw [regularSlice,regularEntry_eq hb y hu]
    exact h g t u hu hs

include B o hs hind hP in
theorem realizesRegular_iff_pointwise {b : EvenOrthogonal.Half m → ℕ} (hb : b none = 0)
    (W : (X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val)
    (a : F.OrientedClasses.{u,v,w} μ φ → R.zeroGroup → ℂ)
    (ha : ∀ X, HasTraceRestriction X ((W X).toLift E hm) L (a X))
    (hac : ∀ X, ContinuousOn (a X) L) :
    M.RealizesRegular E hm hm' ρ b W ↔
      ∀ X g t u, RegularCoordinates (δ g).val (t,u) → u ∈ squareSimpleCoordinates m →
        a X g = twistedEntry t b u (supportSigns hn z X).val := by
  rw [M.realizesRegular_iff E hm hm' ρ b B o hs]
  refine forall_congr' fun X => ?_
  rw [M.traceRestriction_iff_eqOn_squareLocus E hm hm' hind hP (ha X) (hac X)
    (M.continuousOn_regularSlice E hm hm' hind hP hb _)]
  exact M.eqOn_squareLocus_iff E hm hm' hb _ _

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
