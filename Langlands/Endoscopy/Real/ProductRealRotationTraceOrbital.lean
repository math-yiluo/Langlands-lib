import Langlands.Endoscopy.Real.ProductRealRotationTraceProper
import Langlands.Endoscopy.Real.ProductRealRotationTraceSmoothing
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Elliptic orbital integrals for the mirror action -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame.RotationModel

open RealReductive RealReductive.RealReductiveGroup MeasureTheory Set Filter
open EllipticPlanes EllipticCohomology EvenOrthogonal CM Parameter Weil.Archimedean
open scoped RealReductive

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s}
  {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)}
  {d : ℝˣ} {e : Chart d z} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)

local notation "Y" => R.zeroGroup
local notation "σ" => M.mirrorAction E (-1)
local notation "ι" => M.normOneInclusion
local notation "D" => M.negativeCoset E hm hm'
local notation "L" => M.regularLocus E hm hm'

/-- The ordinary group argument of the smoothed character in the mirror trace kernel. -/
def orbitArgument (y g : Y) : Y :=
  (R.fullSliceEquiv (compact_zeroGroup hc ht)).symm (σ (g * y : G) * (g : G)⁻¹)

include hm hm' in
theorem continuous_orbitArgument : Continuous (Function.uncurry (M.orbitArgument E)) :=
  (R.fullSliceEquiv (compact_zeroGroup hc ht)).symm.continuous.comp
    (((M.mirrorAction_continuous E hm hm' (-1)).comp
      ((continuous_subtype_val.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd).inv)

variable {μ : Measure R.zeroGroup} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}

theorem characterKernel_orbitArgument (X : F.OrientedClasses.{u,v,w} μ φ)
    (k : TestFunction R 1) (g y : Y) :
    characterKernel (M.mirrorAction E) X (compact_zeroGroup hc ht) k g y =
      smoothedClassCharacter X k (M.orbitArgument E y g) := rfl

theorem mirror_orbitArgument (y g : Y) :
    E.realMirror * ι (M.orbitArgument E y g) = ι g * (D y).val * (ι g)⁻¹ := by
  rw [M.negativeCoset_apply]
  have hσ (a : G) : M.inclusion (σ a) = E.realMirror * M.inclusion a * E.realMirror⁻¹ := by
    rw [← E.mirrorComponent_neg]
    exact M.mirrorAction_apply E (-1) a
  change E.realMirror * M.inclusion (σ (g * y : G) * (g : G)⁻¹) =
    M.inclusion g * (M.inclusion y * E.realMirror) * (M.inclusion g)⁻¹
  rw [map_mul,map_inv,hσ,map_mul,show E.realMirror⁻¹ = E.realMirror from
    inv_eq_of_mul_eq_one_right E.realMirror_sq]
  simp only [← mul_assoc,E.realMirror_sq,one_mul]

variable {K Q : Set R.zeroGroup} {b : R.zeroGroup → ℂ}

theorem orbitArgument_compact_bound (hK : IsCompact K) (hL : K ⊆ L) (hQ : IsCompact Q) :
    ∃ C : Set Y, IsCompact C ∧ ∀ y ∈ K, ∀ g, M.orbitArgument E y g ∈ Q → g ∈ C := by
  let δ (y : Y) := (D y).val
  let β (y : Y) := E.realMirror * ι y
  have hδ : Continuous δ := continuous_subtype_val.comp (M.negativeCoset E hm hm').continuous
  have hβ : Continuous β := continuous_const.mul (M.isEmbedding_normOneInclusion hm hm').continuous
  have he : ∀ x ∈ δ '' K, HasNoInvariantIsotropicSubspace x := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨t,ht⟩ := hL hy
    exact hasNoInvariantIsotropicSubspace_of_regularChartSet ht
  obtain ⟨C,hC,h⟩ := exists_isCompact_conjugators (hK.image hδ) (hQ.image hβ) he
  have hι : _root_.Topology.IsClosedEmbedding ι := by
    refine ⟨M.isEmbedding_normOneInclusion hm hm',?_⟩
    have hr : range ι = (special m d : Set (full m d)) := by
      ext a
      rw [M.mem_range_normOneInclusion]
      exact ⟨fun ha => Units.ext ha,fun ha => congrArg Units.val (show det m d a = 1 from ha)⟩
    rw [hr]
    exact isClosed_special_real m d
  refine ⟨_,(hι.isCompact_preimage hC).inv,fun y hy g hg => ?_⟩
  change ι g⁻¹ ∈ C
  rw [map_inv]
  apply h _ (mem_image_of_mem δ hy)
  rw [inv_inv]
  exact ⟨_,hg,M.mirror_orbitArgument E hm hm' y g⟩

/-- Integration over the whole norm-one group, with the specified measure. -/
def mirrorOrbital (μ : Measure Y) (b : Y → ℂ) (y : Y) : ℂ :=
  ∫ g : Y, b (M.orbitArgument E y g) ∂μ

theorem hasCompactSupport_orbitArgument (hb : HasCompactSupport b) {y : Y} (hy : y ∈ L) :
    HasCompactSupport (fun g => b (M.orbitArgument E y g)) := by
  have : T2Space G := R.t2Space
  obtain ⟨C,hC,h⟩ := M.orbitArgument_compact_bound E hm hm' isCompact_singleton
    (singleton_subset_iff.mpr hy) hb
  exact HasCompactSupport.intro hC fun g hg => by
    by_contra hne
    exact hg (h y rfl g (subset_tsupport b hne))

section Integration
variable [IsLocallyFiniteMeasure μ]

theorem integrable_orbitArgument (hb : Continuous b) (hbc : HasCompactSupport b)
    {y : Y} (hy : y ∈ L) : Integrable (fun g => b (M.orbitArgument E y g)) μ := by
  have : T2Space G := R.t2Space
  exact (hb.comp ((M.continuous_orbitArgument E hm hm').comp
    (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    (M.hasCompactSupport_orbitArgument E hm hm' hbc hy)

theorem continuousOn_mirrorOrbital (hb : Continuous b) (hbc : HasCompactSupport b) :
    ContinuousOn (M.mirrorOrbital E μ b) L := by
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  rw [continuousOn_iff_continuous_domRestrict,CompactlyCoherentSpace.isCoherentWith.continuous_iff]
  intro S hS
  obtain ⟨C,hC,h⟩ := M.orbitArgument_compact_bound E hm hm'
    (hS.image continuous_subtype_val) (image_subset_iff.mpr fun x _ => x.property) hbc
  have ht : Continuous (Function.uncurry (fun y g => b (M.orbitArgument E y g))) :=
    hb.comp (M.continuous_orbitArgument E hm hm')
  apply ((continuous_parametric_integral_of_continuous (μ := μ) ht hC).comp
    continuous_subtype_val).continuousOn.congr
  intro y hy
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) (s := C)
    (f := fun g => b (M.orbitArgument E y.val g)) fun g hg => by
      by_contra hn
      exact hg (h _ (mem_image_of_mem _ hy) g (subset_tsupport b hn))).symm

end Integration

/-- Truncating the translating variable along an exhaustion gives exact equality
uniformly on compact subsets of the regular elliptic locus for large indices. -/
theorem eventually_mirrorOrbital (μ : Measure Y) (hbc : HasCompactSupport b)
    (hK : IsCompact K) (hL : K ⊆ L) (J : CompactExhaustion Y) :
    ∀ᶠ n in Filter.atTop, ∀ y ∈ K,
      (∫ g in J n, b (M.orbitArgument E y g) ∂μ) = M.mirrorOrbital E μ b y := by
  obtain ⟨C,hC,h⟩ := M.orbitArgument_compact_bound E hm hm' hK hL hbc
  obtain ⟨n,hn⟩ := J.exists_superset_of_isCompact hC
  filter_upwards [Filter.eventually_ge_atTop n] with j hj y hy
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro g hg
  by_contra hh
  exact hg (J.subset hj (hn (h _ hy _ (subset_tsupport b hh))))

theorem mirrorOrbital_conjugate (μ : Measure Y) [μ.IsHaarMeasure] (b : Y → ℂ)
    {y z : Y} (h : Y) (he : (D z).val = ι h * (D y).val * (ι h)⁻¹) :
    M.mirrorOrbital E μ b z = M.mirrorOrbital E μ b y := by
  have := R.isMulRightInvariant_zeroGroup_haar (connectedRealPointsInnerType A G R hc) μ
  have harg (g : Y) : M.orbitArgument E z g = M.orbitArgument E y (g * h) := by
    apply (M.isEmbedding_normOneInclusion hm hm').injective
    apply mul_left_cancel (a := E.realMirror)
    rw [M.mirror_orbitArgument E hm hm',M.mirror_orbitArgument E hm hm',he,map_mul,mul_inv_rev]
    simp only [mul_assoc]
  unfold mirrorOrbital
  simp_rw [harg]
  exact integral_mul_right_eq_self (μ := μ) (fun g => b (M.orbitArgument E y g)) h

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame.RotationModel
