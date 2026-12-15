import Langlands.Covering.KazhdanPatterson.KPArchRegularMatch
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection

/-! # Compact anti-genuine matching tests at infinity -/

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

variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K}
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "L" => GeneralLinear 2 (placeCompletion K w)
local notation "X" => GeneralLinear 2 K

/-- Bi-invariance in the matrix coordinates of an infinite completion. -/
def BiUnitaryIn {𝕜 : Type} [RCLike 𝕜] (e : L ≃ₜ* GeneralLinear 2 𝕜) (f : L → ℂ) : Prop :=
  ∀ (k l : Matrix.unitaryGroup (Fin 2) 𝕜) g,
    f (e.symm (Unitary.toUnits k * g * Unitary.toUnits l)) = f (e.symm g)

variable (v) in
/-- The continuous compactly supported spherical tests in the local linear group. -/
def IsSphericalTest (f : L → ℂ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧
  (∀ hv : v.IsReal, BiUnitaryIn (realLinearIso hv) f) ∧
  (∀ hv : v.IsComplex, BiUnitaryIn (complexLinearIso hv) f)

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 2 c) (he : Even n)
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension

private def inverseCharacter {G : Type} [Group G] (p : E →* G)
    (hp : p.ker = (projection S).ker) : p.ker →* ℂ :=
  (Units.coeHom ℂ).comp ((C.ε.val⁻¹).comp ((S).kernelCoefficient.comp (Subgroup.inclusion hp.le)))

private theorem anti_of_kernel {G : Type} [Group G] (p : E →* G)
    (hp : p.ker = (projection S).ker) (u : E → ℂ)
    (hu : ∀ k : p.ker, ∀ y, u (k.val * y) = inverseCharacter C p hp k * u y) :
    IsAntiGenuine (inl S) C.ε.val u := by
  intro a y
  exact hu ⟨inl S a, by rw [hp, ← range_inl_eq_ker_projection]; exact ⟨a,rfl⟩⟩ y

/-- One test on the local cover matching all regular powers with the reciprocal trace signs. -/
def IsMatchingTest (f : L → ℂ) (u : E → ℂ) : Prop :=
  letI := C.topology w
  Continuous u ∧ HasCompactSupport u ∧ IsAntiGenuine (inl S) C.ε.val u ∧
    ∀ (x : X) (hx : IsRegularSemisimple (x ^ n)), kpTracePlaceMatch C.datum w x
      (kpTraceStarCoordinate C x w (kpRankTwoTraceSigns he x
        (kpTrace_ne_zero_of_regular_even he x hx) w)) f u

theorem exists_matchingTest {f : L → ℂ} (hf : IsSphericalTest v f) :
    ∃ u, IsMatchingTest C he f u := by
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
    let φ := f ∘ e.symm
    have hc : Continuous φ := hf.1.comp e.symm.continuous
    have hφ : HasCompactSupport φ := hf.2.1.comp_homeomorph e.symm.toHomeomorph
    have hfin : (p.ker : Set (C.datum.localCocycle w).Extension).Finite := by
      rw [show p.ker = _ from hk, ← range_inl_eq_ker_projection]
      exact Set.finite_range _
    have := t2Space_of_group_local_homeomorph hp.isLocalHomeomorph
    refine ⟨σ.transfer χ φ, σ.continuous_transfer χ hp hχ hc,
      σ.hasCompactSupport_transfer χ hp (realProjection_surjective C hv) hfin hφ,
      anti_of_kernel C p hk _ (σ.transfer_mul χ φ), ?_⟩
    intro x hx
    have h := real_regular_match C hv x (kpTrace_ne_zero_of_regular_even he x hx) hx χ φ hc
      (hf.2.2.1 hv) σ
    rwa [show (fun y => φ (realLinearIso hv y)) = f by funext y; exact congrArg f (e.symm_apply_apply y)] at h
  · let := C.topology w
    let := C.group w
    let p := complexProjection C hv
    let j := complexLift C hv
    have hj := complexLift_proj C hv
    have hp := complexProjection_local C hv
    have hk := complexProjection_ker C hv
    let χ := inverseCharacter C p hk
    let e := complexLinearIso hv
    let φ := f ∘ e.symm
    have hc : Continuous φ := hf.1.comp e.symm.continuous
    have hφ : HasCompactSupport φ := hf.2.1.comp_homeomorph e.symm.toHomeomorph
    have hfin := complexProjection_finite C hv
    refine ⟨complexTransfer p j hj χ n φ,
      continuous_complexTransfer p j hj χ n hp hfin (NeZero.pos n) (continuous_complexLift C hv) hc,
      hasCompactSupport_complexTransfer p j hj χ n hp hfin (NeZero.pos n) hφ,
      anti_of_kernel C p hk _ (complexTransfer_mul p j hj χ n φ), ?_⟩
    intro x hx
    rw [kpRankTwoTraceSigns_complex he x _ hv]
    have h := complex_regular_match C hv x hx χ φ hc (hf.2.2.2 hv)
    rwa [show (fun y => φ (complexLinearIso hv y)) = f by funext y; exact congrArg f (e.symm_apply_apply y)] at h

/-- The same system of signs gives simultaneous matching and the rational star relation. -/
theorem matchingTest_starFamily
    {f : ∀ v : InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v)) → ℂ}
    {u : ∀ v : InfinitePlace K, (C.datum.localCocycle (.inr v)).Extension → ℂ}
    (hu : ∀ v, IsMatchingTest C he (f v) (u v)) (x : X) (hx : IsRegularSemisimple (x ^ n)) :
    ∃ a : NumberFieldPlace K → rootsOfUnity n K, kpTraceStarFamily C x a ∧
      ∀ v : InfinitePlace K, kpTracePlaceMatch C.datum (.inr v) x
        (kpTraceStarCoordinate C x (.inr v) (a (.inr v))) (f v) (u v) := by
  have ht := kpTrace_ne_zero_of_regular_even he x hx
  exact ⟨kpRankTwoTraceSigns he x ht, kpRankTwoTraceSigns_starFamily C he x hx ht,
    fun v => (hu v).2.2.2 x hx⟩

theorem infiniteMatch_of_matchingTest
    {f : ∀ t : NumberFieldPlace K, GeneralLinear 2 (placeCompletion K t) → ℂ}
    {u : ∀ t : NumberFieldPlace K, (C.datum.localCocycle t).Extension → ℂ}
    (hu : ∀ v, IsMatchingTest C he (f (.inr v)) (u (.inr v))) : kpTraceInfiniteMatch C f u := by
  intro x hx
  exact matchingTest_starFamily C he (f := fun v => f (.inr v)) (u := fun v => u (.inr v)) hu x hx.1

end Langlands.KazhdanPatterson.KPArchRadial
