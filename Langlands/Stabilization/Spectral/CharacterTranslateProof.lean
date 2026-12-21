import Langlands.Stabilization.Spectral.CharacterTranslate
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.Global.AdelicSubgroupUnimodularityProof
import Langlands.Global.AdelicOpenIwasawaCompact
import Langlands.Global.AdelicCharacterLog
import Langlands.HarmonicAnalysis.Distribution.Haar

/-! # Moving a unitary character from the action to the restricted test -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

open SelectedTrace SelectedFourier

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Representation ℂ G E) (χ : G →* Circle) (W : Submodule ℂ E)

/-- Multiplication by a character changes translate relations by a diagonal rescaling. -/
private theorem translate_le (f : G → ℂ) :
    translateSpace ρ W (shift χ 1 f) ≤ translateSpace (characterTwist ρ χ) W f := by
  rintro x ⟨hx, hr⟩
  refine ⟨hx, fun n c k hc => ?_⟩
  simp only [characterTwist_apply, smul_smul]
  apply hr n (fun i => c i * (χ (k i) : ℂ)) k
  intro y
  have h (i : Fin n) : c i * (χ (k i) : ℂ) * shift χ 1 f ((k i)⁻¹ * y) =
      (χ y : ℂ) * (c i * f ((k i)⁻¹ * y)) := by
    have hi : (χ (k i) : ℂ) * ((χ (k i))⁻¹ : Circle) = 1 := by
      rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    simp only [shift, one_mul, map_mul, map_inv, Circle.coe_mul]
    rw [show c i * (χ (k i) : ℂ) * ((((χ (k i))⁻¹ : Circle) : ℂ) * (χ y : ℂ) * f ((k i)⁻¹ * y)) =
        (χ y : ℂ) * (c i * f ((k i)⁻¹ * y)) * ((χ (k i) : ℂ) * ((χ (k i))⁻¹ : Circle)) by ring,
      hi, mul_one]
  simp_rw [h]
  rw [← Finset.mul_sum, hc, mul_zero]

private theorem untwist : characterTwist (characterTwist ρ χ) χ⁻¹ = ρ := by
  ext g x
  simp only [characterTwist_apply, MonoidHom.inv_apply, smul_smul, ← Circle.coe_mul,
    inv_mul_cancel, Circle.coe_one, one_smul]

theorem translateSpace_characterTwist (f : G → ℂ) :
    translateSpace (characterTwist ρ χ) W f = translateSpace ρ W (shift χ 1 f) := by
  refine le_antisymm ?_ (translate_le ρ χ W f)
  have h := translate_le (characterTwist ρ χ) χ⁻¹ W (shift χ 1 f)
  rw [untwist, shift_mul, inv_mul_cancel, one_mul, shift_one] at h
  exact h

variable [MeasurableSpace G] {μ : Measure G}

private theorem measurable_inv_character
    (hχ : AEStronglyMeasurable (fun g => (χ g : ℂ)) μ) :
    AEStronglyMeasurable (fun g => (χ⁻¹ g : ℂ)) μ := by
  simp only [MonoidHom.inv_apply, Circle.coe_inv_eq_conj]
  exact Complex.continuous_conj.comp_aestronglyMeasurable hχ

private theorem pull_estimate (hχ : AEStronglyMeasurable (fun g => (χ g : ℂ)) μ)
    (f : G → ℂ) (h : HasTranslateEstimate ρ μ W (shift χ 1 f)) :
    HasTranslateEstimate (characterTwist ρ χ) μ W f := by
  obtain ⟨a, d, B, C, hB, hC, ha, hd, hb, he⟩ := h
  have hinv := measurable_inv_character χ hχ
  have hspace (n : ℕ) : translateSpace (characterTwist ρ χ) W (shift χ⁻¹ 1 (a n)) =
      translateSpace ρ W (a n) := by
    rw [translateSpace_characterTwist, shift_mul, mul_inv_cancel, one_mul, shift_one]
  refine ⟨fun n => shift χ⁻¹ 1 (a n), d, B, C, hB, hC,
    fun n => integrable_shift 1 hinv (ha n), fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [hspace]; exact hd n
  · rw [hspace]; exact hb n
  · have hn (g : G) : ‖f g - shift χ⁻¹ 1 (a n) g‖ = ‖shift χ 1 f g - a n g‖ := by
      have h' := norm_shift χ⁻¹ 1 (shift χ 1 f - a n) g
      rw [norm_one, one_mul] at h'
      have e : shift χ⁻¹ 1 (shift χ 1 f - a n) = f - shift χ⁻¹ 1 (a n) := by
        have hs : shift χ⁻¹ 1 (shift χ 1 f) = f := by
          rw [shift_mul, inv_mul_cancel, one_mul, shift_one]
        conv_rhs => lhs; rw [← hs]
        ext g
        simp only [shift, Pi.sub_apply, mul_sub]
      rw [e] at h'
      exact h'
    simp_rw [hn]
    exact he n

theorem hasTranslateEstimate_characterTwist
    (hχ : AEStronglyMeasurable (fun g => (χ g : ℂ)) μ) (f : G → ℂ) :
    HasTranslateEstimate (characterTwist ρ χ) μ W f ↔ HasTranslateEstimate ρ μ W (shift χ 1 f) := by
  refine ⟨?_, pull_estimate ρ χ W hχ f⟩
  have h := pull_estimate (characterTwist ρ χ) χ⁻¹ W (measurable_inv_character χ hχ) (shift χ 1 f)
  rwa [untwist, shift_mul, inv_mul_cancel, one_mul, shift_one] at h

end Langlands.Stabilization.Spectral

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.HarmonicAnalysis Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

namespace Langlands.Stabilization.Spectral

section Restricted

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "H" => AdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "Place₀" => Langlands.Global.FinitePlace F
local notation "Hp" => fun p : Place₀ => PlaceGroupPoints F G (Sum.inr p)

variable (χ : AdelicGroupPoints F G →* Circle)

theorem smooth_infinite_character {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hχ : Continuous χ) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
    ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞
      (fun x => (χ (ofInfinite F G x) : ℂ)) := by
  let _ := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let _ := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let _ := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let ψ := Circle.toUnits.comp (χ.comp (ofInfinite F G).toMonoidHom)
  have hc : Continuous ψ := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact continuous_subtype_val.comp (hχ.comp (ofInfinite F G).continuous)
  have h := LinearLieGroup.finiteDimensionalUnitHomSmooth
    (InfiniteAdelicGroupPoints.smoothModel F d) H∞ ℂ Measure.haar ψ hc
  exact Units.contMDiff_val.comp h

variable (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F))

omit [LocallyOfFiniteType G.X.hom] in
private theorem finite_insertion (p : Place₀) (x : Hp p) :
    infinite F G (ofPlace F G (.inr p) x) = 1 := by
  apply (InfiniteAdelicGroupPoints.completions F G).injective
  funext w
  rw [map_one, InfiniteAdelicGroupPoints.completions_apply,
    ← atInfinitePlace_eq_atPlace_infinite, Pi.one_apply]
  exact atPlace_ofPlace_of_ne F G (.inr p) (.inl w) (by simp) x

omit [LocallyOfFiniteType G.X.hom] in
private theorem factor_character
    (hK : ∀ x ∈ CanonicalSelectedTrace.outside (G := G) L V, χ x = 1)
    (s : Finset Place₀) (x : H) (hV : ∀ p ∈ V, p ∉ s → atPlace F G (.inr p) x = 1)
    (hL : ∀ p ∉ V, atPlace F G (.inr p) x ∈ L p) (hs : s ⊆ V) :
    χ x = χ (ofInfinite F G (infinite F G x)) *
      ∏ p ∈ s, χ (ofPlace F G (.inr p) (atPlace F G (.inr p) x)) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.prod_empty, mul_one, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    apply hK
    refine ⟨by rw [map_mul, map_inv, infinite_ofInfinite, mul_inv_cancel], ?_, ?_⟩
    · intro p hp
      rw [map_mul, map_inv, atPlace_inr_ofInfinite, hV p hp (by simp), inv_one, mul_one]
    · intro p hp
      rw [map_mul, map_inv, atPlace_inr_ofInfinite, inv_one, mul_one]
      exact hL p hp
  | @insert p s hp ih =>
    let g := ofPlace F G (.inr p) (atPlace F G (.inr p) x)
    have hpV := hs (Finset.mem_insert_self p s)
    have hother (q : Place₀) (hq : q ≠ p) : atPlace F G (.inr q) (g⁻¹ * x) =
        atPlace F G (.inr q) x := by
      rw [map_mul, map_inv, atPlace_ofPlace_of_ne F G _ _ (by simpa), inv_one, one_mul]
    have h1 (q : Place₀) (hq : q ∈ V) (hq' : q ∉ s) : atPlace F G (.inr q) (g⁻¹ * x) = 1 := by
      by_cases e : q = p
      · subst q
        rw [map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel]
      · rw [hother q e, hV q hq (by simp [e, hq'])]
    have ht := ih (g⁻¹ * x) h1 (fun q hq => by
      rw [hother q (by rintro rfl; contradiction)]
      exact hL q hq) (Finset.Subset.trans (Finset.subset_insert _ _) hs)
    rw [map_mul χ, map_inv χ, map_mul (infinite F G), map_inv, finite_insertion,
      inv_one, one_mul] at ht
    rw [Finset.prod_insert hp, mul_left_comm, ← inv_mul_eq_iff_eq_mul]
    refine ht.trans (congrArg (_ * ·) (Finset.prod_congr rfl fun q hq => ?_))
    rw [hother q (by rintro rfl; contradiction)]

omit [LocallyOfFiniteType G.X.hom] in
private theorem local_character (hχ : ∀ x ∈ normOneSubgroup F G, χ x = 1)
    (p : Place₀) (hL : IsCompact (L p : Set (Hp p))) :
    IsLocallyConstant (fun x => (χ (ofPlace F G (.inr p) x) : ℂ)) := by
  let i := ofPlace F G (.inr p)
  have ht (x : Hp p) (hx : x ∈ L p) : χ (i x) = 1 := by
    apply hχ
    exact compactSubgroup_le_normOneSubgroup F G ((L p).toSubgroup.map i)
      (hL.image (continuous_ofPlace F G (.inr p))) ⟨x, hx, rfl⟩
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (L p : Set (Hp p)),
    (L p).isOpen.preimage (continuous_const.mul continuous_id), by simp, ?_⟩
  intro y hy
  have he := ht _ hy
  rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at he
  exact congrArg (fun z : Circle => (z : ℂ)) he.symm

omit [LocallyOfFiniteType G.X.hom] in
private theorem shift_restrictedAdelicTest
    (hχ : ∀ x ∈ normOneSubgroup F G, χ x = 1)
    (hL : ∀ p, IsCompact (L p : Set (Hp p)))
    (hK : ∀ x ∈ CanonicalSelectedTrace.outside (G := G) L V, χ x = 1)
    (finf : H∞ → ℂ) (fs : ∀ p : Place₀, SchwartzBruhat (Hp p)) :
    SelectedFourier.shift χ 1 (restrictedAdelicTest L V finf fs) =
      restrictedAdelicTest L V (fun x => (χ (ofInfinite F G x) : ℂ) * finf x)
        (fun p => Distribution.multiplyTest
          ⟨fun y => (χ (ofPlace F G (.inr p) y) : ℂ), local_character χ L hχ p (hL p)⟩
          (fs p)) := by
  classical
  funext x
  simp only [SelectedFourier.shift, one_mul, restrictedAdelicTest, Set.indicator_apply,
    Set.mem_ofPred_eq, Distribution.multiplyTest_apply]
  split
  · rename_i hx
    have h := congrArg Circle.coeHom
      (factor_character χ L V hK V x (fun _ hp hn => (hn hp).elim) hx le_rfl)
    rw [map_mul, map_prod] at h
    rw [Finset.prod_mul_distrib]
    change Circle.coeHom (χ x) * _ = _
    rw [h]
    exact mul_mul_mul_comm _ _ _ _
  · exact mul_zero _

end Restricted

open SelectedTrace SelectedFourier

theorem characterTranslate : CharacterTranslateStatement := by
  intro base F _ _ G _ _ hG d hsmooth χ hc hχ ν L V c hL hcompact finf fs
  let _ := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let _ := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let _ := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
  let _ : LieGroup I (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  intro hsminf hsupp hf
  let incl := (ofInfinite F G).toMonoidHom
  let K := CanonicalSelectedTrace.outside (G := G) L V
  have hK : ∀ x ∈ K, χ x = 1 :=
    fun x hx => hχ x (compactSubgroup_le_normOneSubgroup F G K hcompact hx)
  have hsm : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (χ (incl x) : ℂ)) :=
    smooth_infinite_character χ hsmooth hc
  let ℓ := twistDifferential I χ incl
  have hℓ := twistDifferential_lie I (χ := χ) («ι» := incl) hsm
  let ν' := ν.comp (centerShift (-ℓ) (neg_lie_eq_zero hℓ))
  let c' := fun g => (χ g : ℂ)⁻¹ * c g
  have hν : ν'.comp (centerShift ℓ hℓ) = ν := by
    apply AlgHom.ext
    intro z
    change ν (centerShift (-ℓ) _ (centerShift ℓ _ z)) = ν z
    apply congrArg ν
    simpa only [neg_neg] using centerShift_neg (-ℓ) (neg_lie_eq_zero hℓ) z
  have hcc : (fun g => (χ g : ℂ) * c' g) = c := by
    funext g
    exact mul_inv_cancel_left₀ (Circle.coe_ne_zero _) _
  have hspace := selectedSubspace_characterTwist_of_contMDiff I
    (norm_canonicalL2RightAction hG) (χ := χ) («ι» := incl) hsm ν' (awayPoints F G V) c' hK
  rw [hν, hcc] at hspace
  have hm : AEStronglyMeasurable (fun g => (χ g : ℂ))
      (Measure.haar : Measure (AdelicGroupPoints F G)) :=
    (continuous_subtype_val.comp hc).aestronglyMeasurable
  rw [hspace, hasTranslateEstimate_characterTwist _ χ _ hm]
  have ht := integrable_shift 1 hm hf
  rw [shift_restrictedAdelicTest χ L V hχ hL hK] at ht ⊢
  let _ : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff
  exact base F G hG d hsmooth ν' L V c'
    (fun x => (χ (incl x) : ℂ) * finf x) _ (hsm.mul hsminf)
    (HasCompactSupport.mul_left (f := fun x => (χ (incl x) : ℂ)) hsupp) ht

end Langlands.Stabilization.Spectral
