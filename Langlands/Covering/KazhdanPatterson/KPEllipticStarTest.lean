import Langlands.Covering.KazhdanPatterson.KPEllipticStarNonvanishing
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftOfTrace
import Langlands.Covering.KazhdanPatterson.KPTraceGeometricSum

/-! # Elliptic matching tests with nonzero linear trace -/

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands HarmonicAnalysis MeasureTheory Set _root_.Topology
open NormalizedTwoCocycle.Extension (projection projection_inl inl)
open GeneralLinear.Iwasawa (diagonalUnits)
open Classification (HasScalarCharacter)
open Hecke.TestFunction (characteristic)

attribute [local instance] trivialCoefficientAction

universe u

set_option maxHeartbeats 1000000 in
/-- One choice of Haar measure on the covering center allows elliptic matching
pairs with nonzero trace for every essentially square-integrable linear
representation whose scalar character kills the roots of unity. -/
def KPEllipticStarTestStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)],
    0 < r → ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    let τ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, τ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.t2Space F
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    letI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center τ.Extension)]
      [BorelSpace (Subgroup.center τ.Extension)] (μZ : Measure Fˣ) [μZ.IsHaarMeasure]
      (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure],
    ∃ νZ : Measure (Subgroup.center τ.Extension), νZ.IsHaarMeasure ∧
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
    (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W)
      (hπ : IsAdmissible π), π.IsIrreducible → IsEssentiallySquareIntegrable π →
    HasScalarCharacter π GeneralLinear.scalar ω →
    ∃ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat τ.Extension),
      (∀ z, f z = kpStarPullback hn κ H c ε ft z) ∧
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage τ n ∧ IsRegularElliptic (projection τ y)) ∧
      IsEllipticSupported f ∧ AreKPCentralAverageMatching hn κ H c ε μZ νZ ω f ft ∧
      Character.distribution μ π hπ f ≠ 0

set_option maxHeartbeats 1000000 in
theorem kpEllipticStarTest : KPEllipticStarTestStatement.{u} := by
  classical
  intro F _ _ _ _ _ r n _ _ hr hn hζ κ H c hH τ hτ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  intro _ _ _ _ μZ _ μ _
  have := BaseChange.generalLinear_isMulRightInvariant F r μ
  obtain ⟨νZ, hνZ, hpair⟩ := kpRegularStarPullbackTest hr hn hζ κ H c hH hτ D μZ
  refine ⟨νZ, hνZ, ?_⟩
  intro ε ω hω W _ _ π hπ hi hs hact
  have := (Representation.irreducible_iff_isSimpleModule_asModule π).mp hi
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear r F)) π.asModule
  have hopen := hact.isOpen_ker GeneralLinear.scalarContinuous.continuous hπ.1
  obtain ⟨x, b, _, hx, hb, hne⟩ := kpEllipticStarNonvanishing hr hn hζ κ H c hH hτ ε ω hω π hπ hi hs hact
  let s := kpTwistedStarMap hn κ H c x
  obtain ⟨U, hU, hUx, hinj⟩ := D.isLocalHomeomorph_projection.isLocallyInjective s
  have hp : projection τ s = x ^ n := projection_kpTwistedStarMap hn κ H c x
  have hdet : s ∈ determinantPowerPreimage τ n := by
    change projection τ s ∈ determinantPowerSubgroup n r F
    rw [hp, mem_determinantPowerSubgroup, map_pow]
    exact ⟨_, rfl⟩
  have he : IsRegularElliptic (projection τ s) := hp.symm ▸ hx
  have ho : IsOpen (determinantPowerPreimage τ n : Set τ.Extension) :=
    (determinantPowerPreimageOpenSubgroup n τ hn D).isOpen
  obtain ⟨A, hAc, hA, hAx, hAU⟩ := exists_isCompact_isClopen_subset
    (hU.inter (ho.inter ((isOpen_regularElliptic F r).preimage D.continuous_projection)))
    (show s ∈ _ from ⟨hUx, hdet, he⟩)
  obtain ⟨V, hV, hv⟩ := kpRegularStarDistribution hn κ H c ε D μ (Character.distribution μ π hπ)
    b x hx.1 (fun t ht => hb t ht μ) A hA hAc hAx (hinj.mono (hAU.trans inter_subset_left))
  obtain ⟨J, hJc, hJ, hJs, hsub⟩ := exists_isCompact_isClopen_subset
    (hA.isOpen.inter (isOpen_interior.preimage D.continuous_projection))
    (show s ∈ _ from ⟨hAx, show projection τ s ∈ interior V by rw [hp]; exact mem_interior_iff_mem_nhds.mpr hV⟩)
  have hJA := hsub.trans inter_subset_left
  have hJV : projection τ '' J ⊆ V := image_subset_iff.mpr
    (hsub.trans (inter_subset_right.trans (preimage_mono interior_subset)))
  let ft := characteristic hJ hJc
  have hft (y : τ.Extension) (hy : ft y ≠ 0) :
      y ∈ determinantPowerPreimage τ n ∧ IsRegularElliptic (projection τ y) :=
    (hAU (hJA ((Hecke.TestFunction.support_characteristic hJ hJc).subset hy))).2
  obtain ⟨f, hf, hm⟩ := hpair ε ft (fun y hy => ⟨(hft y hy).1, (hft y hy).2.1⟩)
  refine ⟨f, ft, hf, hft, ?_, hm ω hopen, ?_⟩
  · intro z hz
    apply kpTrace_elliptic_of_power (n := n)
    by_contra h
    apply hz
    rw [hf, kpStarPullback, Finset.sum_eq_zero, mul_zero, zero_div]
    intro a _
    suffices ft (inl τ a * kpTwistedStarMap hn κ H c z) = 0 from mul_eq_zero_of_left this _
    by_contra ha
    apply h
    have hpz : projection τ (kpTwistedStarMap hn κ H c z) = z ^ n := projection_kpTwistedStarMap hn κ H c z
    simpa only [map_mul, projection_inl, one_mul, hpz] using (hft _ ha).2
  · have h := hv J hJ.isOpen hJc hJA hJV f hf
    have hpos : 0 < μ.real (projection τ '' J) := ENNReal.toReal_pos
      ((D.isOpenMap_projection J hJ.isOpen).measure_ne_zero μ ⟨_, s, hJs, rfl⟩)
      (hJc.image D.continuous_projection).measure_lt_top.ne
    intro hz
    rw [hz, mul_zero] at h
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hne h.symm

end Langlands.KazhdanPatterson
