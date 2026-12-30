import Langlands.Stabilization.Geometric.RegularCentralOrbit
import Langlands.Stabilization.Geometric.HeckeSmoothCutoff
import Langlands.Stabilization.Geometric.HeckeCompactSmooth

/-! Central character averaging of smooth compactly supported functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.AlgebraicGeometry.PointTopology _root_.AlgebraicGeometry CategoryTheory
open Filter Topology MeasureTheory MeasureTheory.Measure Set
open scoped Classical CategoryTheory.MonObj Pointwise

universe u
namespace Langlands.Stabilization.Geometric.GeometricTests.CentralAverage
open Ordinary.RationalTest OrbitalLift
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology domainTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  Descent.CentralPeriod.localTopology

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V}

/-- Central inclusion with codomain restricted to the height subgroup. -/
def incl (W : GlobalCentralTorus M) (V : Finset (Place F)) (j : M.Indices V) :
    W.Points V →* W.domain V j :=
  (W.embedAt V j).codRestrict (W.domain V j) ((centralHeight W).2.2.2 V j)

theorem closed_incl (W : GlobalCentralTorus M) (V : Finset (Place F)) (j : M.Indices V) :
    IsClosedEmbedding (incl W V j) :=
  (closed_domain W V j).isClosedEmbedding_subtypeVal.of_comp_iff.mp (center_closedEmbedding W V j)

local instance group (W : GlobalCentralTorus M) (V : Finset (Place F)) : IsTopologicalGroup (W.Points V) :=
  (closed_incl W V (M.indices V (Classical.choice M.nonempty))).isEmbedding.isInducing.isTopologicalGroup _

local instance t2 (W : GlobalCentralTorus M) (V : Finset (Place F)) : T2Space (W.Points V) :=
  (closed_incl W V (M.indices V (Classical.choice M.nonempty))).isEmbedding.t2Space

local instance lc (W : GlobalCentralTorus M) (V : Finset (Place F)) : LocallyCompactSpace (W.Points V) :=
  (closed_incl W V (M.indices V (Classical.choice M.nonempty))).locallyCompactSpace

local instance countable (W : GlobalCentralTorus M) (V : Finset (Place F)) :
    SecondCountableTopology (W.Points V) :=
  (closed_incl W V (M.indices V (Classical.choice M.nonempty))).isEmbedding.secondCountableTopology

local instance measurable (W : GlobalCentralTorus M) (V : Finset (Place F)) :
    MeasurableSpace (W.Points V) := borel _
local instance borelSpace (W : GlobalCentralTorus M) (V : Finset (Place F)) :
    BorelSpace (W.Points V) := ⟨rfl⟩

theorem continuous_local (ζ : W.Character) (v : Place F) : Continuous (ζ.localCharacter v) := by
  let T : GroupScheme (Spec (CommRingCat.of F)) := W.Z.toGrp
  let : IsAffine T.X.left := W.induced.isAffine
  let : IsAffineHom T.X.hom := W.induced.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsAffine (W.localTorus v).Z.X.left := (W.localTorus v).induced.isAffine
  have : IsAffine (GaloisPointComparison.baseChanged F (AtPlace F v) T).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback T.X.hom (GaloisPointComparison.baseMap F (AtPlace F v)))
    infer_instance
  let : TopologicalSpace (rationalPoints (GaloisPointComparison.baseChanged F (AtPlace F v) T)) :=
    rationalPointTopology (AtPlace F v) (GaloisPointComparison.baseChanged F (AtPlace F v) T).X
  have h1 : Continuous (rationalPoints.map (W.identify v).inv) :=
    continuous_rationalPointMap (AtPlace F v) (W.identify v).inv.hom.hom
  let : TopologicalSpace (T.affinePoints (CommAlgCat.of F (AtPlace F v))) := T.affinePointsTopologicalSpace _
  let : TopologicalSpace (T.affinePoints (CommAlgCat.of F (placeCompletion F v))) := T.affinePointsTopologicalSpace _
  have h2 := (GaloisPointComparison.baseChangeCoeffContinuousMulEquiv F (AtPlace F v) T).continuous
  have h3 : Continuous (T.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)) :=
    T.continuous_affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)
      (by exact AtPlace.continuous_equiv v)
  exact (ζ.atPlace v).continuous.comp (h3.comp (h2.comp h1))

theorem continuous_character (ζ : W.Character) (V : Finset (Place F)) :
    Continuous (fun z => (ζ.onPlaces V z : ℂ)) := by
  apply Units.continuous_val.comp
  exact continuous_finsetProd (f := fun v : V => fun z : W.Points V => ζ.localCharacter v.val (z v))
    Finset.univ fun v _ => (continuous_local ζ v.val).comp (continuous_apply v)

variable (ζ : W.Character) (ν : Measure (W.Points V)) {f : W.Domain V → ℂ}

/-- The forward central translate is weighted by the character, so the
result transforms by the inverse character. -/
def average (f : W.Domain V → ℂ) (y : W.Domain V) : ℂ :=
  ∫ z, (ζ.onPlaces V z : ℂ) * f ⟨y.1,incl W V y.1 z * y.2⟩ ∂ν

theorem equivariant [ν.IsMulLeftInvariant] (f : W.Domain V → ℂ) (j : M.Indices V)
    (x : W.domain V j) (z : W.Points V) :
    average ζ ν f ⟨j,incl W V j z * x⟩ = (ζ.onPlaces V z : ℂ)⁻¹ * average ζ ν f ⟨j,x⟩ := by
  change (∫ a, (ζ.onPlaces V a : ℂ) * f ⟨j,incl W V j a * (incl W V j z * x)⟩ ∂ν) =
    _ * ∫ a, (ζ.onPlaces V a : ℂ) * f ⟨j,incl W V j a * x⟩ ∂ν
  rw [← integral_mul_left_eq_self («μ» := ν) (fun a => (ζ.onPlaces V a : ℂ) * f ⟨j,incl W V j a * x⟩) z,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  rw [map_mul,Units.val_mul,mul_assoc,inv_mul_cancel_left₀ (ζ.onPlaces V z).ne_zero,
    mul_comm z a,map_mul,mul_assoc]

theorem support (hf : HasCompactSupport f) : CompactSupportMod W V (average ζ ν f) := by
  let S : Set (W.Domain V) := {y | y.2 ∈ Set.range (incl W V y.1) *
    (Sigma.mk (β := fun i => ↥(W.domain V i)) y.1 ⁻¹' tsupport f)}
  have hc : IsClosed S := by
    refine isClosed_sigma_iff.mpr fun i => ?_
    have hi : IsCompact (Sigma.mk (β := fun k => ↥(W.domain V k)) i ⁻¹' tsupport f) :=
      IsClosedEmbedding.sigmaMk.isCompact_preimage hf
    exact (closed_incl W V i).isClosed_range.mul_right_of_isCompact hi
  have hs : Function.support (average ζ ν f) ⊆ S := by
    rintro ⟨i,y⟩ (hy : average ζ ν f ⟨i,y⟩ ≠ 0)
    by_contra hh
    apply hy
    apply integral_eq_zero_of_ae
    filter_upwards with z
    apply mul_eq_zero_of_right
    by_contra hn
    exact hh ⟨_,⟨z⁻¹,rfl⟩,incl W V i z * y,subset_closure hn,
      by simp only [map_inv,inv_mul_cancel_left]⟩
  refine ⟨tsupport f,hf,?_⟩
  rintro ⟨i,y⟩ hy
  obtain ⟨_,⟨z,rfl⟩,a,ha,he⟩ := closure_minimal hs hc hy
  refine ⟨⟨i,a⟩,ha,z,?_⟩
  exact congrArg (fun t : W.domain V i => (⟨i,t.val⟩ : M.Points V)) he.symm

theorem smooth [IsFiniteMeasureOnCompacts ν] (hs : SmoothOnDomain W V f)
    (hf : HasCompactSupport f) : SmoothOnDomain W V (average ζ ν f) := by
  intro i x
  obtain ⟨A,hA,ha⟩ := exists_compact_mem_nhds x
  let C := Sigma.mk (β := fun k => ↥(W.domain V k)) i ⁻¹' tsupport f
  have hC : IsCompact C := IsClosedEmbedding.sigmaMk.isCompact_preimage hf
  let B := incl W V i ⁻¹' (C * A⁻¹)
  have hB : IsCompact B := (closed_incl W V i).isCompact_preimage (hC.mul hA.inv)
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let m := ν.comap (Subtype.val : B → W.Points V)
  have : IsFiniteMeasure m := by
    constructor
    unfold m
    rw [(MeasurableEmbedding.subtype_coe hB.measurableSet).comap_apply,
      Set.image_univ,Subtype.range_coe]
    exact hB.measure_lt_top
  let l (t : B) := incl W V i t.val
  let b (t : B) := (ζ.onPlaces V t.val : ℂ)
  have hl : Continuous l := (closed_incl W V i).continuous.comp continuous_subtype_val
  have hb : Continuous b := (continuous_character ζ V).comp continuous_subtype_val
  obtain ⟨I,hI,c,φ,hc,hd,he⟩ := ArchAverage.smooth_average m hl
    (continuous_const (y := (1 : W.domain V i))) hb hs x
  refine ⟨I,hI,c,φ,hc,hd,?_⟩
  filter_upwards [ha,he] with y hy hey
  refine Eq.trans ?_ hey
  let g (z : W.Points V) := (ζ.onPlaces V z : ℂ) * f ⟨i,incl W V i z * y⟩
  have hz : ∀ z, z ∉ B → g z = 0 := by
    intro z h
    apply mul_eq_zero_of_right
    by_contra hn
    exact h ⟨_,show incl W V i z * y ∈ C from subset_closure hn,_,Set.inv_mem_inv.mpr hy,
      by simp only [mul_inv_cancel_right]⟩
  change (∫ z, g z ∂ν) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← integral_subtype_comap hB.measurableSet]
  simp only [ArchAverage.average,mul_one]
  rfl

end Langlands.Stabilization.Geometric.GeometricTests.CentralAverage
