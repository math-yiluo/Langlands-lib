import Langlands.Endoscopy.Real.ProductRealRotationTraceSimple
import Langlands.Endoscopy.Real.ProductRealRotationTraceHaar

/-! # Open elliptic patches and continuity of the intrinsic entries -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame.RotationModel
open EllipticPlanes EllipticCohomology EllipticSliced TorusCocycle Filter
open EvenOrthogonal (Half full special)
open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive

variable {m : ℕ} {d : ℝˣ} {y t z : PairSigns m} {e : Chart d z} {b : Half m → ℕ}

/-- The negative coset elements admitting the given plane signs and some regular
coordinates in `U`, with no fixed choice of chart. -/
def regularPatch (d : ℝˣ) (t : PairSigns m) (U : Set (simpleCoordinates m)) :
    Set (NegativeCoset m d) :=
  {x | ∃ u ∈ U, RegularCoordinates x.val (t,u.val)}

private def changeChart (a : full m d) (x : NegativeCoset m d) : NegativeCoset m d :=
  ⟨a * x.val * a⁻¹,by rw [map_mul,map_mul,map_inv,mul_right_comm,mul_inv_cancel,one_mul,x.property]⟩

private theorem continuous_changeChart (a : full m d) : Continuous (changeChart a) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

private theorem regularPatch_of_changeChart {j : Chart d t} (J : ComplexChart j)
    {a : full m d} {x : NegativeCoset m d} {U : Set (simpleCoordinates m)}
    (h : changeChart a x ∈ twistedChartSaturation J (Subtype.val '' U)) : x ∈ regularPatch d t U := by
  obtain ⟨g,_,⟨u,hu,rfl⟩,he⟩ := h
  refine ⟨u,hu,?_⟩
  have hr : RegularCoordinates (g.val * (changeChart a x).val * g.val⁻¹) (t,u.val) :=
    ⟨⟨j,J,(J.realizes_iff_realMirror _ _).mpr he⟩,u.property⟩
  have h' := (hr.conjugate g.val⁻¹).conjugate a⁻¹
  simpa only [changeChart,inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using h'

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s}
  {hn : s.NO = 2 * (m + 1)} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
  (hind : LinearIndependent ℝ F.form) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hP : R.IsCartanPositiveSystem 𝔥 P)

include M hm hm' hind hP

theorem isOpen_regularPatch (t : PairSigns m) {U : Set (simpleCoordinates m)} (hU : IsOpen U) :
    IsOpen (regularPatch d t U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨u,hu,⟨j,J,hx⟩,_⟩
  have hz := ((realEllipticSignature m d).1 z).mp ⟨e⟩
  have ht' := ((realEllipticSignature m d).1 t).mp ⟨j⟩
  have hp : positivePlanes t = positivePlanes z :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (ht'.trans hz.symm)
  obtain ⟨f,p,hf⟩ := M.exists_ordered_chart ⟨t,hp⟩
  obtain ⟨K⟩ := realEllipticComplexification m d t f
  let a := j.transport f rfl
  have ha : (changeChart a x).val = f.rotate u.val * K.realMirror := by
    change a * x.val * a⁻¹ = _
    rw [(J.realizes_iff_realMirror _ _).mp hx]
    exact J.transport_twisted_real K u.val
  have hW := (isOpen_simpleCoordinates m).isOpenEmbedding_subtypeVal.isOpenMap _ hU
  have h := M.twistedChartSaturation_mem_nhds_simple K hm hm' hind hP p hf u.property ha
    (hW.mem_nhds (Set.mem_image_of_mem _ hu))
  filter_upwards [(continuous_changeChart a).continuousAt.preimage_mem_nhds h] with y hy
  exact regularPatch_of_changeChart K hy

theorem isOpen_regularLocus : IsOpen (M.regularLocus E hm hm') := by
  have he : M.regularLocus E hm hm' = (M.negativeCoset E hm hm') ⁻¹'
      (⋃ t, regularPatch d t Set.univ) := by
    ext g
    rw [Set.mem_preimage,Set.mem_iUnion]
    constructor
    · rintro ⟨t,j,J,u,hu,hs⟩
      exact ⟨t,⟨u,hs⟩,Set.mem_univ _,⟨j,J,hu⟩,hs⟩
    · rintro ⟨t,u,_,⟨j,J,hu⟩,hs⟩
      exact ⟨t,j,J,u.val,hu,hs⟩
  rw [he]
  exact (isOpen_iUnion fun t => M.isOpen_regularPatch hm hm' hind hP t isOpen_univ).preimage
    (M.negativeCoset E hm hm').continuous

theorem continuousAt_regularSlice (hb : b none = 0) (y : PairSigns m) {g : R.zeroGroup}
    (hg : g ∈ M.regularLocus E hm hm') : ContinuousAt (M.regularSlice E hm hm' b y) g := by
  obtain ⟨⟨t,u⟩,hu⟩ := exists_regularCoordinates_iff.mpr hg
  let v : simpleCoordinates m := ⟨u,hu.2⟩
  apply tendsto_def.mpr
  intro S hS
  obtain ⟨T,hTS,hT,htg⟩ := mem_nhds_iff.mp hS
  let U := {w : simpleCoordinates m | twistedEntry t b w.val y ∈ T}
  have hU : IsOpen U := hT.preimage (continuous_twistedEntry t b y)
  have hp : M.negativeCoset E hm hm' g ∈ regularPatch d t U := by
    refine ⟨v,?_,hu⟩
    rw [regularSlice,regularEntry_eq hb y hu] at htg
    exact htg
  have ho := M.isOpen_regularPatch hm hm' hind hP t hU
  filter_upwards [(M.negativeCoset E hm hm').continuous.continuousAt.preimage_mem_nhds
    (ho.mem_nhds hp)] with g' hg'
  obtain ⟨w,hw,he⟩ := hg'
  change regularEntry b y (M.negativeCoset E hm hm' g').val ∈ S
  rw [regularEntry_eq hb y he]
  exact hTS hw

theorem continuousOn_regularSlice (hb : b none = 0) (y : PairSigns m) :
    ContinuousOn (M.regularSlice E hm hm' b y) (M.regularLocus E hm hm') :=
  fun _ hg => (M.continuousAt_regularSlice E hm hm' hind hP hb y hg).continuousWithinAt

theorem isOpen_nonzeroSlice (hb : b none = 0) (y : PairSigns m) :
    IsOpen (M.nonzeroSlice E hm hm' b y) := by
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have hc := M.continuousAt_regularSlice E hm hm' hind hP hb y hg.1
  filter_upwards [hc.preimage_mem_nhds (isOpen_ne.mem_nhds hg.2)] with g' hg'
  exact (M.mem_nonzeroSlice_iff E hm hm').mpr hg'

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame.RotationModel
