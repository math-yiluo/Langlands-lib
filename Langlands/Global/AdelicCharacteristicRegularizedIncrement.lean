import Langlands.Global.AdelicCharacteristicShellMeasure
import Langlands.Global.AdelicRegularizedPairingIncrement
import Langlands.Global.ArthurTruncationRay

/-! # Unfolding the characteristic-to-regularized increment -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter TensorProduct
open scoped CategoryTheory.MonObj Classical TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace ArthurTruncation AdelicGroupPoints AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "T" => fam.T
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Vg" => fam.coroots.realCorootSpan
local notation "QG" => NormOneRationalQuotient F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "dP[" I "]" =>
  LeftCosetSpace.haarQuotientMeasure (parabolicRationalNormOneSubgroup (fam.p I))
    (isDiscrete_parabolicRationalNormOneSubgroup (fam.p I))
local notation "proj[" I "]" => LeftCosetSpace.projectionOfLE (fam.parabolicRationalNormOneSubgroup_le I)
local notation "Δ₀" => simpleFinset fam.ν fam.connectedReductive fam.maximalSplit

omit [NumberField F] in
private theorem fullWeight_nonneg_of_simple_nonneg {S : V T} (hS : ∀ α ∈ Δ, 0 ≤ eval T α S)
    {α : characterLattice T} (hα : α ∈ Δ) :
    0 ≤ ArthurRelative.weight fam.connectedReductive fam.maximalSplit fam.ν fam.coroots Δ α S := by
  let w := ArthurRelative.weight fam.connectedReductive fam.maximalSplit fam.ν fam.coroots Δ α
  let v : V T := (1 : ℝ) ⊗ₜ[ℤ] fam.ν
  have hpos {t : ℝ} (ht : 0 < t) : 0 ≤ w S + t * w v := by
    have hr (β : characterLattice T) (hβ : β ∈ Δ) : 0 < eval T β (S + t • v) := by
      rw [map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (hS β hβ) (mul_pos ht (cocharacter_simple_pos hβ))
    have hp := fullWeight_pos_of_simple_pos fam.connectedReductive fam.maximalSplit fam.generic
      fam.coroots hr hα
    change 0 < w (S + t • v) at hp
    simpa only [map_add, map_smul, smul_eq_mul] using hp.le
  have hcont : Continuous (fun t : ℝ => w S + t * w v) := by fun_prop
  have htend : Tendsto (fun t : ℝ => w S + t * w v) (𝓝[>] 0) (𝓝 (w S)) := by
    simpa using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact ge_of_tendsto htend (hnear.mono fun _ ht => hpos ht)

/-- The actual characteristic shell integral pulled back to the family's rational
parabolic quotient, using the same ambient Haar measure. -/
def presentedCharacteristicShellIntegral (I : Idx) (T₀ Tp S : V T) (f : QG → ℂ) : ℂ :=
  ∫ q in fam.presentedCharacteristicShellLift I hK C T₀ Tp S, f (proj[I] q) ∂dP[I]

/-- At a common regularity threshold, the change in the characteristic-to-regularized
discrepancy is the sum of exact differences on the proper shells. Pullbacks to the
presented quotients are integrable on those shells whenever the full upper integral
is integrable. -/
def CharacteristicRegularizedIncrementStatement : Prop :=
  C.compactSubgroup = K → IsRationalCovering C → ∀ T₀ : V T, ∃ R > 0,
    ∀ Tp S : V T, (∀ α ∈ Δ, R ≤ eval T α Tp) →
      Tp ∈ Vg → S ∈ Vg → (∀ α ∈ Δ, 0 ≤ eval T α S) →
    ∀ (f : QG → ℂ), IntegrableOn f (fam.truncationRegion hK C T₀ (Tp + S)) dG →
    ∀ (vol : Idx → ℝ) (data : ∀ I : Idx, fam.UnitaryPairingExpansion I), (∀ I, (data I).IsRegular) →
      let discrepancy (X : V T) :=
        (∫ q in fam.truncationRegion hK C T₀ X, f q ∂dG) - fam.regularizedPairing vol data X
      (∀ I, IntegrableOn (f ∘ proj[I]) (fam.presentedCharacteristicShellLift I hK C T₀ Tp S) dP[I]) ∧
      discrepancy (Tp + S) - discrepancy Tp =
        ∑ᶠ Q : {Q : Idx // Q ≠ fam.top},
          (fam.presentedCharacteristicShellIntegral hK C Q.val T₀ Tp S f -
            ∑ᶠ I : {I : Idx // I ≤ Q.val},
              (vol I.val : ℂ) * (data I.val).relativeFaceIntegral I.property Tp S)

set_option maxHeartbeats 3100000 in
theorem characteristicRegularizedIncrement : fam.CharacteristicRegularizedIncrementStatement hK C := by
  intro hC hcov T₀
  let : Finite Idx :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).finite_subsets.to_subtype
  let : Fintype Idx := Fintype.ofFinite _
  obtain ⟨R₁, hR₁, hsum⟩ := exists_integral_characteristicRegion_eq_sum_shellRegions
    fam.connectedReductive fam.maximalSplit fam.generic fam.coroots
    (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C hC hcov T₀
  obtain ⟨R₂, _, hproj⟩ := fam.measurePreserving_presentedCharacteristicShellProjection hK C hC hcov T₀
  refine ⟨max R₁ R₂, hR₁.trans_le (le_max_left _ _), fun Tp S hcut hT hS hdom f hf vol data hreg => ?_⟩
  let region := characteristicShellRegion fam.connectedReductive fam.maximalSplit fam.coroots
    (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C
  let A (X : V T) := ∫ q in fam.truncationRegion hK C T₀ X, f q ∂dG
  let B (I : Idx) := fam.presentedCharacteristicShellIntegral hK C I T₀ Tp S f
  have hcover := characteristicRegion_eq_iUnion_shellRegions fam.connectedReductive fam.maximalSplit
    fam.generic fam.coroots (fam.isIwasawaCompact_standardBot hK)
    fam.bijective_restrictToTorus_bot C hC hcov T₀ Tp S
  have hint (I : Idx) : IntegrableOn f (region I T₀ Tp S) dG := by
    apply hf.mono_set
    change region I T₀ Tp S ⊆ characteristicRegion fam.connectedReductive fam.maximalSplit fam.coroots
      (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C T₀ (Tp + S)
    rw [hcover]
    exact subset_iUnion (fun J => region J T₀ Tp S) I
  have hmp (I : Idx) := hproj Tp S (fun α hα => (le_max_right R₁ R₂).trans (hcut α hα)) I
  refine ⟨fun I => (hmp I).integrable_comp_of_integrable (hint I), ?_⟩
  have hB (I : Idx) : B I = ∫ q in region I T₀ Tp S, f q ∂dG := by
    unfold B presentedCharacteristicShellIntegral
    have he := integral_map (hmp I).measurable.aemeasurable
      ((hmp I).map_eq.symm ▸ (hint I).aestronglyMeasurable)
    rw [(hmp I).map_eq] at he
    exact he.symm
  have hupper : A (Tp + S) = ∑ I, B I := by
    simpa only [A, truncationRegion, region, ← hB, finsum_eq_sum_of_fintype] using
      hsum Tp S (fun α hα => (le_max_left R₁ R₂).trans (hcut α hα)) f dG hf
  have hweights (α : characterLattice T) (hα : α ∈ Δ₀) :
      0 ≤ ArthurRelative.weight fam.connectedReductive fam.maximalSplit fam.ν fam.coroots (Δ₀ : Set _) α S := by
    rw [coe_simpleFinset]
    exact fam.fullWeight_nonneg_of_simple_nonneg hdom ((mem_simpleFinset _ _).mp hα)
  have htop : B fam.top = A Tp := by
    rw [hB]
    exact congrArg (fun D : Set QG => ∫ q in D, f q ∂dG)
      (characteristicShellRegion_top fam.connectedReductive fam.maximalSplit fam.coroots
        (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C T₀ Tp S hweights)
  have hchar : A (Tp + S) - A Tp = ∑ᶠ Q : {Q : Idx // Q ≠ fam.top}, B Q.val := by
    rw [hupper, ← htop, finsum_eq_sum_of_fintype, ← Finset.subtype_univ (fun Q : Idx => Q ≠ fam.top),
      Finset.sum_subtype_eq_sum_filter B]
    have he : Finset.univ.filter (fun Q : Idx => Q ≠ fam.top) = Finset.univ.erase fam.top := by
      ext Q
      simp
    rw [he, ← Finset.sum_erase_add _ _ (Finset.mem_univ fam.top), add_sub_cancel_right]
  have hregPair := fam.regularizedPairingIncrement vol data Tp S hT hS hdom hreg
  change (A (Tp + S) - fam.regularizedPairing vol data (Tp + S)) -
      (A Tp - fam.regularizedPairing vol data Tp) = _
  rw [sub_sub_sub_comm, hchar, hregPair]
  simp only [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, B]

end Langlands.Global.StandardParabolicFamily
