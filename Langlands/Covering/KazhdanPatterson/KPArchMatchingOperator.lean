import Langlands.Covering.KazhdanPatterson.KPArchMatchingTest
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Matching operators given by weighted composition -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open JacquetLanglands TraceFormula KTheory NumberField HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (projection inl range_inl_eq_ker_projection)
attribute [local instance] trivialCoefficientAction

open private inverseCharacter anti_of_kernel from Langlands.Covering.KazhdanPatterson.KPArchMatchingTest

section Proper
open Set
variable {𝕜 : Type} [RCLike 𝕜]
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜

theorem isProperMap_radialRep {n : ℕ} (hn : 0 < n) :
    IsProperMap (radialRep (𝕜 := 𝕜) (n : ℝ)⁻¹) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_radialRep _, ?_⟩
  intro s hs
  have hU : IsCompact (Set.range (fun k : U => Unitary.toUnits k)) := by
    apply isCompact_range
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
    exact continuous_subtype_val
  apply ((hU.mul (hs.image (continuous_radialRep n))).mul hU).of_isClosed_subset
    (hs.isClosed.preimage (continuous_radialRep _))
  intro g hg
  obtain ⟨k,l,he⟩ := radialRep_one g
  refine ⟨_, ⟨_, mem_range_self k, _, ⟨_, hg, rfl⟩, rfl⟩, _, mem_range_self l, ?_⟩
  rw [radialRep_mul _ (by positivity), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  exact he.symm

end Proper
variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K}
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "L" => GeneralLinear 2 (placeCompletion K w)
local notation "X" => GeneralLinear 2 K

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 2 c) (he : Even n)
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension

variable (v) in
/-- A single weight and proper matrix substitution valid for every spherical slice. -/
structure MatchingOperator where
  point : L → L
  proper : IsProperMap point
  weight : E → ℂ
  continuous : letI := C.topology w; Continuous weight
  anti : IsAntiGenuine (inl S) C.ε.val weight
  match_test : ∀ (f : L → ℂ), IsSphericalTest v f → ∀ (x : X) (hx : IsRegularSemisimple (x ^ n)),
    kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w (kpRankTwoTraceSigns he x
      (kpTrace_ne_zero_of_regular_even he x hx) w)) f (fun y => weight y * f (point y.right))

variable (v) in
theorem nonempty_matchingOperator : Nonempty (MatchingOperator v C he) := by
  rcases v.isReal_or_isComplex with hv | hv
  · have hn : n = 2 := (eq_one_or_eq_two_of_isReal hζ hv).resolve_left (by
      rintro rfl; exact (by decide : ¬ Even 1) he)
    subst n
    let := C.topology w
    let := C.group w
    let p := realProjection C hv
    have hp := realProjection_covering C hv
    have hk := realProjection_ker C hv
    let χ := inverseCharacter C p hk
    have hχ (k : p.ker) : ‖χ k‖ = 1 := by
      let := Fintype.ofFinite (rootsOfUnity 2 K)
      exact Analysis.norm_finiteCharacter C.ε.val⁻¹ k.val.left
    obtain ⟨σ⟩ := PolarSection.nonempty hp
    let e := realLinearIso hv
    let d := radialRep (𝕜 := ℝ) (2 : ℝ)⁻¹
    have hd : IsProperMap d := by simpa using isProperMap_radialRep (𝕜 := ℝ) zero_lt_two
    let b := fun _ : GeneralLinear 2 ℝ => (1 : ℂ)
    refine ⟨⟨e.symm ∘ d ∘ e, e.symm.toHomeomorph.isProperMap.comp (hd.comp e.toHomeomorph.isProperMap),
      σ.transfer χ b, σ.continuous_transfer χ hp hχ continuous_const,
      anti_of_kernel C p hk _ (σ.transfer_mul χ b), ?_⟩⟩
    intro f hf x hx
    let φ := f ∘ e.symm
    have h := real_regular_match C hv x (kpTrace_ne_zero_of_regular_even he x hx) hx χ φ
      (hf.1.comp e.symm.continuous) (hf.2.2.1 hv) σ
    rw [show (fun y => φ (realLinearIso hv y)) = f by funext y; exact congrArg f (e.symm_apply_apply y)] at h
    convert h using 1
    funext y
    change σ.transfer χ b y * φ (d (p y)) = σ.transfer χ φ y
    simp only [PolarSection.transfer, halfTransfer, b, d, Complex.real_smul]
    split <;> simp [p, mul_assoc]
  · let := C.topology w
    let := C.group w
    let p := complexProjection C hv
    let j := complexLift C hv
    have hj := complexLift_proj C hv
    have hp := complexProjection_local C hv
    have hk := complexProjection_ker C hv
    let χ := inverseCharacter C p hk
    let e := complexLinearIso hv
    let d := radialRep (𝕜 := ℂ) (n : ℝ)⁻¹
    have hd : IsProperMap d := isProperMap_radialRep (NeZero.pos n)
    let b := fun _ : GeneralLinear 2 ℂ => (1 : ℂ)
    refine ⟨⟨e.symm ∘ d ∘ e, e.symm.toHomeomorph.isProperMap.comp (hd.comp e.toHomeomorph.isProperMap),
      complexTransfer p j hj χ n b,
      continuous_complexTransfer p j hj χ n hp (complexProjection_finite C hv) (NeZero.pos n)
        (continuous_complexLift C hv) continuous_const,
      anti_of_kernel C p hk _ (complexTransfer_mul p j hj χ n b), ?_⟩⟩
    intro f hf x hx
    rw [kpRankTwoTraceSigns_complex he x _ hv]
    let φ := f ∘ e.symm
    have h := complex_regular_match C hv x hx χ φ (hf.1.comp e.symm.continuous) (hf.2.2.2 hv)
    rw [show (fun y => φ (complexLinearIso hv y)) = f by funext y; exact congrArg f (e.symm_apply_apply y)] at h
    convert h using 1
    funext y
    change complexTransfer p j hj χ n b y * φ (d (p y)) = complexTransfer p j hj χ n φ y
    simp [complexTransfer, radialTransfer, b, d, Complex.real_smul, mul_assoc]

variable {C he}

/-- Transfer by a fixed weighted substitution. -/
def MatchingOperator.apply (T : MatchingOperator v C he) (f : L → ℂ) (y : E) : ℂ :=
  T.weight y * f (T.point y.right)

theorem MatchingOperator.isMatchingTest (T : MatchingOperator v C he) {f : L → ℂ}
    (hf : IsSphericalTest v f) : IsMatchingTest C he f (T.apply f) := by
  let := C.topology w
  let := C.group w
  have hp := C.proj w
  have h : IsProperMap (projection S) := by
    apply Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap
      (NormalizedTwoCocycle.Extension.projection_surjective S)
    rw [← range_inl_eq_ker_projection]
    exact Set.finite_range _
  have : T2Space L := by
    rcases v.isReal_or_isComplex with hv | hv
    · exact (realLinearIso hv).symm.toHomeomorph.t2Space
    · exact (complexLinearIso hv).symm.toHomeomorph.t2Space
  have := t2Space_of_group_local_homeomorph hp
  refine ⟨T.continuous.mul (hf.1.comp (T.proper.continuous.comp hp.continuous)),
    ?_, ?_, T.match_test f hf⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      ((T.proper.comp h).isCompact_preimage hf.2.1.isCompact)
    intro y hy
    exact subset_tsupport f fun hz => hy (by rw [MatchingOperator.apply, show f (T.point y.right) = 0 from hz, mul_zero])
  · intro a y
    simp [MatchingOperator.apply, T.anti a y, mul_assoc]

end Langlands.KazhdanPatterson.KPArchRadial
