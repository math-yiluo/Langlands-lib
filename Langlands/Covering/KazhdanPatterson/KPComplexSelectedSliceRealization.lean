import Langlands.Covering.KazhdanPatterson.KPComplexSelectedContinuationPair
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceSimpleNormalization
import Langlands.Covering.KazhdanPatterson.KPArchimedeanSelectedSlices
import Langlands.Covering.KazhdanPatterson.KPCoverBorelInducedLaw
import Langlands.Covering.GenuineBorelRightTranslation

/-! # Complex principal series for the selected slice span -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Global hiding InfinitePlace
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open _root_.MeasureTheory
open scoped Classical RestrictedProduct NNReal

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n m : ℕ} [NeZero n]
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1) {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsComplex)

open Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (inl)
open scoped Matrix.Norms.Operator
set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "E" => D.cocycle.Extension
local notation "G" => GeneralLinear r ℂ
local notation "V" => (Fin r → ℂ)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "qC" => (Sum.inr ⟨v₀, hv⟩ : ArchimedeanPlaceIndex K)
local notation "I" => KTheory.NumberFieldPlace K
local notation "v∞" => (Sum.inr v₀ : I)
local notation "P" => ArchimedeanPlaceModel.ofIsComplex hv
local notation "E₀" q:max => (D.localCocycle q).Extension
local notation "loc" => D.localEmbedding v∞

variable (c : ℤ) (ε : A →* ℂˣ)
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c

private theorem genuineSliceLift [TopologicalSpace E] [IsTopologicalGroup E]
    {σ : RationalGL K r →* E} (U : UnipotentLiftFamily p σ) (ω : M →* ℂˣ)
    (S : Finset I) (hvS : v∞ ∈ S) (f : E → ℂ) (φ : (∀ q : S, E₀ q.val) → ℂ)
    (Φ : ∀ q, E₀ q → ℂ) (hf : f ∈ borelInducedFunctions p U M hM ω)
    (hgen : IsGenuine (inl D.cocycle) ε f) (hΦ : ∀ q ∉ S, Φ q 1 = 1)
    (hfactor : ∀ z : D.RestrictedLocalCovers, f (D.coverMap z) =
      φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ S}, Φ q.val (z q.val))
    (ψ : E₀ v∞ → ℂ) (hψ : ψ ∈ kpSelectedPlaceSliceSpan φ ⟨v∞, hvS⟩) :
    ∃ g ∈ borelInducedFunctions p U M hM ω, IsGenuine (inl D.cocycle) ε g ∧ g ∘ loc = ψ := by
  let B := borelInducedFunctions p U M hM ω
  let W : Submodule ℂ (E → ℂ) :=
    { carrier := {g | g ∈ B ∧ IsGenuine (inl D.cocycle) ε g}
      zero_mem' := ⟨B.zero_mem, isGenuine_zero⟩
      add_mem' := fun ha hb => ⟨B.add_mem ha.1 hb.1, ha.2.add hb.2⟩
      smul_mem' := fun a _ ha => ⟨B.smul_mem a ha.1, ha.2.smul a⟩ }
  let L : (E → ℂ) →ₗ[ℂ] (E₀ v∞ → ℂ) :=
    { toFun := fun g => g ∘ loc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let d₀ : DecidableEq I := inferInstance
  let d₁ : DecidableEq I := Classical.decEq I
  let span (d : DecidableEq I) := letI := d; kpSelectedPlaceSliceSpan φ ⟨v∞, hvS⟩
  let embed (d : DecidableEq I) := letI := d; D.localEmbedding v∞
  have hspan : span d₁ ≤ W.map L := by
    apply kpSelectedSliceSpan_le D S ⟨v∞, hvS⟩ f φ Φ hΦ hfactor
    intro z _
    change (fun x => f (embed d₁ x * D.coverMap z)) ∈ W.map L
    rw [congrArg embed (Subsingleton.elim d₁ d₀)]
    refine ⟨Whittaker.rightTranslation ℂ E (D.coverMap z) f,
      ⟨rightTranslation_mem_borelInducedFunctions U hM ω hf _, ?_⟩, rfl⟩
    intro a x
    change f (inl D.cocycle a * x * D.coverMap z) = _
    rw [mul_assoc, hgen]
    rfl
  have hspan₀ : span d₀ ≤ W.map L := (congrArg span (Subsingleton.elim d₁ d₀)) ▸ hspan
  obtain ⟨g, hg, he⟩ := hspan₀ hψ
  exact ⟨g, hg.1, hg.2, he⟩

variable (C : (D.localCocycle (Sum.inr v₀)).Extension ≃* A × GeneralLinear (m + 1) ℂ)
  {i j : Fin (m + 1)}

/-- The polar parameters, and hence the data for the root character, work
simultaneously for all the selected complex slices of a genuine induced section. -/
def KPComplexSelectedSliceRealizationStatement (i j : Fin r) : Prop :=
  (∀ a : A, a ^ n = 1) →
  (∀ y, (C y).2 = Matrix.GeneralLinearGroup.map (P).ringEquiv.toRingHom y.right) →
  (∀ a, C (inl (D.localCocycle v∞) a) = (a, 1)) →
  ∀ [TopologicalSpace E] [IsTopologicalGroup E] {σ : RationalGL K r →* E}
    (U : UnipotentLiftFamily p σ), IsLocalHomeomorph p →
  ∀ (ω : M →* ℂˣ), Continuous ω →
  ∀ (χ : HeckeCharacter K), IsKPRootPowerHeckeCharacter D c ω i j χ →
    ∃ (k : Fin r → ℤ) (e : V) (d : ComplexCharacterData),
      IsComplexCharacterPresentation hv (χ.infiniteComponent v₀) d ∧
      d.weight = (n : ℤ) * (k i - k j) ∧ d.exponent = (n : ℂ) * (e i - e j) ∧
    ∀ (S : Finset I) (hvS : v∞ ∈ S) (f : E → ℂ) (φ : (∀ q : S, E₀ q.val) → ℂ)
      (Φ : ∀ q, E₀ q → ℂ),
      f ∈ borelInducedFunctions p U M hM ω → IsGenuine (inl D.cocycle) ε f →
      IsInfiniteCompactFinite p f → (∀ q ∉ S, Φ q 1 = 1) →
      (∀ z : D.RestrictedLocalCovers, f (D.coverMap z) =
        φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ S}, Φ q.val (z q.val)) →
      ∀ ψ ∈ kpSelectedPlaceSliceSpan φ ⟨v∞, hvS⟩,
        ∃ F : V → G → ℂ, IsKPComplexFlatFamily k F ∧
          F e ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k e))
            (unitaryCompact ℂ r) ∧
          ∀ ν y, kpLocalHeightCharacter D ν v∞ y * ψ y = (ε (C y).1 : ℂ) * F (ν + e) (C y).2

set_option maxHeartbeats 1300000 in
theorem kpComplexSelectedSliceRealization :
    KPComplexSelectedSliceRealizationStatement D hv c ε C i j := by
  intro hA hC hCi top tg σ U hp ω hω χ hχ
  let s₀ : G →* E₀ v∞ := C.symm.toMonoidHom.comp (MonoidHom.inr _ _)
  let s := (loc).comp s₀
  have hproj (y : E₀ v∞) : p (loc y) = (P).inclusion r (C y).2 := by
    let b := kpSelectedArchimedeanEmbedding qC D y
    exact ((P).inclusion_coveredFactorProjection p b).symm.trans
      (congrArg ((P).inclusion r) ((projection_kpSelectedArchimedeanEmbedding qC D y).trans
        (hC y).symm))
  have hs (x : G) : p (s x) = (P).inclusion r x := by
    change p (loc (C.symm (1, x))) = _
    rw [hproj, C.apply_symm_apply]
  have hP : Continuous ((P).inclusion r) :=
    (AdelicGL.ofInfinite K r).continuous.comp
      ((archimedeanGLCoordinates K r).symm.continuous.comp (P).contMDiff_mixedInclusion.continuous)
  have hsc : Continuous s := continuous_lift_of_isLocalHomeomorph hp
    (powerMapOpenAtOne_generalLinear r n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    (kpNumberFieldAdelicProjection_ker_le_center D) (kpNumberFieldAdelicProjection_ker_pow D hA)
    ((P).inclusion r) hP s hs
  obtain ⟨k, e, hdiag, hflat⟩ := kpComplexPlaceFlatRestriction D c hv U ω hA hω s hs hsc
  obtain ⟨d, hd, hdw, hde⟩ := kpComplexPlaceRootWeights D c hv hA s hs ω k e hdiag i j χ hχ
  refine ⟨k, e, d, hd, hdw, hde, ?_⟩
  intro S hvS f φ Φ hf hgen hfin hΦ hfactor ψ hψ
  obtain ⟨g, hg, hggen, hge⟩ := genuineSliceLift D c ε U ω S hvS f φ Φ hf hgen hΦ hfactor ψ hψ
  obtain ⟨_, hsm, _, htor, hunip⟩ := (mem_borelInducedFunctions p U M hM ω g).mp hg
  let F := kpComplexPlaceFlatFamily D s 1 e g
  have hF : IsKPComplexFlatFamily k F := hflat g hsm (fun ν =>
    (flatBorelFamily_inducedLaw_iff D c σ U ω ν g).mpr ⟨htor, hunip⟩) 1 (by rw [map_one, map_one])
  have hval (ν : V) (x : G) : F (ν + e) x = flatBorelFamily p g ν (s x) := by
    simp only [F, kpComplexPlaceFlatFamily, add_sub_cancel_right, map_one, mul_one,
      borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact ν (one_mem _), inv_one, one_mul]
  refine ⟨F, hF, ⟨hF.1 e, ?_⟩, ?_⟩
  · have he : F e = fun x => ψ (s₀ x) := by
      funext x
      simpa only [zero_add, flatBorelFamily_zero, ← hge, Function.comp_apply, s, MonoidHom.comp_apply] using hval 0 x
    rw [he]
    exact kpArchimedeanSelectedSlices D P s₀ hs S hvS f φ Φ hfin hΦ hfactor ψ hψ
  · intro ν y
    have hy : loc y = inl D.cocycle (C y).1 * s (C y).2 := by
      have hy₀ : y = inl (D.localCocycle v∞) (C y).1 * s₀ (C y).2 := by
        apply C.injective
        rw [map_mul, hCi]
        change C y = _ * C (C.symm (1, (C y).2))
        rw [C.apply_symm_apply]
        simp
      exact (congrArg (loc) hy₀).trans (by rw [map_mul, D.localEmbedding_inl]; rfl)
    rw [hval, flatBorelFamily_eq_borelIwasawaHeightCharacter, ← hge]
    change borelIwasawaHeightCharacter ν (p (loc y)) * g (loc y) = _
    rw [hproj, hs, hy, hggen, mul_left_comm]

end Langlands.KazhdanPatterson
