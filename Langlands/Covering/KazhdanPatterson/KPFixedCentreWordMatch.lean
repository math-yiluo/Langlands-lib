import Langlands.Covering.KazhdanPatterson.KPFixedCentreOutsideSelectors
import Langlands.Covering.KazhdanPatterson.KPTraceTameTransfer
import Langlands.Covering.KazhdanPatterson.KPTraceLocalWord
import Langlands.Covering.KazhdanPatterson.KPSplitUnitHeckeIntegrals

/-! # Matching outside Hecke operators with ordered linear words -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Hecke.HeckeAlgebra Langlands.Hecke.TestFunction Filter Function Set
open scoped Classical Pointwise

/-- The two local subword constructions preserve the same order. -/
theorem kpWordAt_eq_placeWord {W I : Type} [DecidableEq W] (v : W) (l : List (W × I × Bool)) :
    kpWordAt v l = kpTracePlaceWord v l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : v = t.1
    · subst v
      simp [kpWordAt, ih, kpTracePlaceWord]
    · simp [kpWordAt, ih, kpTracePlaceWord, h, Ne.symm h]

section Corner
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) [Group H] [TopologicalSpace H]
  (e : H ≃ₜ* G) (b : H → ℂ)

/-- Compactness of the two Hecke supports suffices for associativity,
even for a factor supported only modulo the centre. -/
theorem kpTwistedConvolution_mul (hb : Continuous (b ∘ e.symm)) (a d : Corner μ J hJ) :
    kpTwistedConvolution μ J hJ e (a * d) b =
      kpTwistedConvolution μ J hJ e a (kpTwistedConvolution μ J hJ e d b) := by
  funext y
  let f : SchwartzBruhat G := Corner.toHeckeAlgebra μ J hJ a
  let g : SchwartzBruhat G := Corner.toHeckeAlgebra μ J hJ d
  let k := fun z : G => b ((e.symm z)⁻¹ * y)
  have hk : Continuous k := by
    have h := hb.comp (continuous_inv.mul (continuous_const (y := e y)))
    simpa only [k, Pi.mul_apply, Function.comp_def, map_mul, map_inv, e.symm_apply_apply] using h
  change (∫ z, (∫ x, f x * g (x⁻¹ * z) ∂μ) * k z ∂μ) =
    ∫ x, f x * (∫ z, g z * b ((e.symm z)⁻¹ * ((e.symm x)⁻¹ * y)) ∂μ) ∂μ
  calc
    _ = ∫ z, (∫ x, (f x * g (x⁻¹ * z)) * k z ∂μ) ∂μ := by
      simp_rw [integral_mul_const]
    _ = ∫ x, (∫ z, (f x * g (x⁻¹ * z)) * k z ∂μ) ∂μ := by
      apply integral_integral_swap_of_hasCompactSupport
      · exact ((f.continuous.comp continuous_snd).mul
          (g.continuous.comp (continuous_snd.inv.mul continuous_fst))).mul (hk.comp continuous_fst)
      · apply HasCompactSupport.of_support_subset_isCompact
          (((isCompact_support f).mul (isCompact_support g)).prod (isCompact_support f))
        rintro ⟨z,x⟩ hp
        change (f x * g (x⁻¹ * z)) * k z ≠ 0 at hp
        have hfg := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1
        exact ⟨⟨x, hfg.1, x⁻¹ * z, hfg.2, by simp⟩, hfg.1⟩
    _ = _ := by
      congr 1
      funext x
      rw [← integral_mul_left_eq_self (fun z => (f x * g (x⁻¹ * z)) * k z) x]
      simp only [k, inv_mul_cancel_left, map_mul, mul_inv_rev, mul_assoc, integral_const_mul]

theorem kpTwistedConvolution_word (hb : ∀ k ∈ J, ∀ y, b (e.symm k * y) = b y)
    {I : Type} (f : I → Corner μ J hJ) (l : List (I × Bool)) :
    kpTwistedConvolution μ J hJ e (kpCornerWord f l) b =
      kpTraceInsertWord (X := fun _ : I × Bool => G) (fun _ => μ) (fun _ => ⇑e.symm)
        (fun z => kpTraceCornerLetter (f z.1) z.2) l b := by
  have hinv : ∀ k ∈ J.toSubgroup, ∀ y, (b ∘ e.symm) (k * y) = (b ∘ e.symm) y := by
    intro k hk y
    simpa only [Function.comp_apply, map_mul] using hb k hk (e.symm y)
  induction l with
  | nil =>
    have h := kpCornerConvolution_one (G := fun _ : Unit => G) () μ J hJ (b ∘ e.symm)
      (fun k => hinv k.val k.property)
    funext y
    change (∫ x, (1 : Corner μ J hJ) x * b ((e.symm x)⁻¹ * y) ∂μ) = b y
    simpa only [kpCornerConvolution, Function.comp_apply, map_mul, map_inv, e.symm_apply_apply]
      using congrFun h (e y)
  | cons t l ih =>
    rw [show kpCornerWord f (t :: l) = (if t.2 then star (f t.1) else f t.1) * kpCornerWord f l
      from List.prod_cons, kpTwistedConvolution_mul μ J hJ e b
        (continuous_of_openSubgroup_leftInvariant J.isOpen hinv), ih]
    rfl
end Corner

namespace KPTraceCoverData
open GeneralLinear KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl)
open Global Automorphic CompletionPadic Correspondence Unramified KPSphericalCuspidalFamily
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "I" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => C.traceLocalEquiv v
local notation "B" => (C.datum.localCocycle (.inl v)).Extension
local notation "Z" => (Subgroup.center (σ).Extension).subtype
local notation "ε" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "A" => kpFinitePlace_rootsOfUnity_pow (n := n) v
local notation "E" => padicField v
local notation "X" => FiniteLocalGL K (r+1) v
local notation "L" => Fin (r+2) × Bool
private local instance (r : ℕ) : T2Space (FiniteLocalGL K (r+1) v) :=
  (E).canonicalTopologicalData.generalLinearT2Space (r+1)
private local instance (r : ℕ) : (sphericalHaar E r).IsHaarMeasure := sphericalHaar_isHaar E r

/-- Insert the linear standard tests and their adjoints in the indicated order. -/
def linearWordFactor (l : List L) (f : G → ℂ) : G → ℂ :=
  kpTraceInsertWord («X» := fun _ : L => X) (fun _ => sphericalHaar E r)
    (fun _ => kpTraceLinearCoordinate v)
    (fun z => kpTraceCornerLetter (standardHeckeElement E r z.1) z.2) l f

variable (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "D" => C.tameSplit v hv

/-- Spherical orbital transfer gives matching for the same convolution
operators used to select the outside parameter in the central sector. -/
theorem IsTameWordOperator.match_of_transfer
    {T : List L → (B → ℂ) → B → ℂ} (hT : C.IsTameWordOperator v T)
    (χ : Fˣ →* ℂˣ) (η : Subgroup.center (σ).Extension →* ℂˣ)
    (hε : ∀ a, η ⟨inl σ a, (σ).inl_mem_center a⟩ = (ε).val a)
    (hunr : ∀ z : Subgroup.center (σ).Extension, z.val ∈ (D).lift.range → η z = 1)
    (hp : ∀ z : Fˣ, η ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n A z⟩ = χ z)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    {f : G → ℂ} {u : B → ℂ}
    (hf : IsSphericalCosetFunction I scalar χ 1 1 f)
    (hu : IsSphericalCosetFunction (D).lift.range Z η 1 1 (u ∘ j)) (l : List L) :
    kpTraceFiniteMatch C v (linearWordFactor v l f) (T l u) := by
  obtain ⟨_, ϖ, hϖ, _, μ, hμ, rfl⟩ := hT
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := (D).locallyCompactSpace
  have := localSplit_secondCountableTopology σ D
  have := (D).t2Space
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter σ D (kpFinitePlace_natCast_ne_zero v)) μ
  have := HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ
  let J := kpLiftOpenSubgroup σ D
  have hJ : IsCompact (J : Set (σ).Extension) := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
  let e := C.traceLocalHomeomorph v D
  have hleft : ∀ k ∈ J, ∀ y, u (e.symm k * y) = u y := by
    intro k hk y
    have h := hu.biInvariant k hk 1 (D).lift.range.one_mem ((j).symm y)
    change u ((j) k * y) = u y
    simpa only [mul_one, Function.comp_apply, map_mul, MulEquiv.apply_symm_apply] using h
  have hm := C.tameWordMatch v hv χ η hε hunr hp ho hr μ J hJ rfl hϖ hf hu l
  have he := kpTwistedConvolution_word μ J hJ e u hleft (kpCoverStandardTest σ μ J hJ ϖ) l
  rw [show C.tameWordFactor v hv μ ϖ l u = _ from he]
  exact hm

end KPTraceCoverData
end Langlands.KazhdanPatterson
