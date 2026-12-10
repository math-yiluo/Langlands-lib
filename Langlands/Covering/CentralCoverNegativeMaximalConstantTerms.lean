import Langlands.Covering.CentralCoverCuspidalExponentLineBound
import Langlands.Covering.CentralCoverRelativeFibreBound
import Langlands.Covering.CentralCoverNegativeExponentVanishing
import Langlands.Global.AdelicGoodPositionIwasawaCompactProof

/-! Simultaneous vanishing when all maximal relative constant terms have negative exponents. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set TensorProduct
open scoped Classical CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints InfiniteAdelicGroupPoints PositiveRealTorus AdelicSiegelFactors RepresentationGrowth
open StandardParabolicFamily AdelicSubgroupPoints StandardConstantTerm WeightedSiegel

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (j : CoverStandardRadicalLifts fam π σ)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "B₀" => (Subtype.mk ∅ (empty_subset (simpleRelativeRoots fam.i fam.ν)) : Idx)
local notation "aG" => positiveMap F G fam.T fam.i fam.T (𝟙 fam.T)
local notation "U[" J "]" => standardUnipotent fam.i fam.ν (Subtype.val J)
local notation "V[" J "]" => adelicPoints F G U[J]
local notation "X[" J "]" => AdelicSubgroupPoints.RationalQuotient F G U[J]
local notation "p₀" => Standard.parabolicHom fam.i fam.ν ∅
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)

omit [IsTopologicalGroup E] in
include hπ in
/-- The lifted radical of a larger standard parabolic is contained in the
lifted radical of a smaller one. -/
theorem coverCosetSubgroup_antitone {Q R : Idx} (hQR : Q ≤ R) :
    j.coverCosetSubgroup R ≤ j.coverCosetSubgroup Q := by
  have hle : U[R] ≤ U[Q] :=
    (((standardParabolicOrder F G fam.connectedReductive fam.T fam.i fam.maximalSplit
      fam.ν fam.generic).1 Q.val R.val Q.property R.property).2 hQR).2
  apply sup_le_sup_left _
  rintro _ ⟨w, rfl⟩
  exact ⟨adelicInclusion F G hle w, DFunLike.congr_fun (j.lift_comp_adelicInclusion hπ hle) w⟩

include hπ hσ in
private theorem constantTerm_sub_own (Q : Idx) {f : E → ℂ} (hf : Continuous f)
    (hΛ : IsLeftInvariantUnder Λ f) : j.constantTerm Q (f - j.constantTerm Q f) = 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let closed := isClosed_adelicPoints_standardUnipotent F G fam.i fam.ν Q.val
  let : IsClosed (V[Q] : Set A) := closed
  let : CompactSpace X[Q] := compactSpace_standardUnipotent F G fam.i fam.ν
    fam.connectedReductive fam.maximalSplit fam.generic Q.val Q.property
  let : BorelSpace X[Q] := rationalQuotientBorelSpace F G U[Q]
  let ν := normalizedRationalQuotientHaarMeasure F G U[Q]
  let : IsProbabilityMeasure ν := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U[Q]
  let Γ := AdelicSubgroupPoints.rationalSubgroup F G U[Q]
  have hQinv := (j.constantTerm_invariant hπ hσ Q hf.measurable hΛ).2
  funext x
  let F₀ := LeftCosetSpace.lift Γ (fun u => f (j.lift Q u * x)) (by
    intro r u
    have hP : r.val.val ∈ parabolicPrincipalSubgroup F p₀ := by
      rw [parabolicPrincipalSubgroup_eq_minimalParabolicImage F fam.i fam.ν]
      exact rationalSubgroup_standardUnipotent_le F G fam.i fam.ν (hG := fam.connectedReductive)
        (hi := fam.maximalSplit) (hν := fam.generic) Q.val Q.property r.val r.property
    have hr : j.lift Q r.val ∈ Λ := ⟨⟨r.val.val, hP⟩,
      ((j.isLift Q).rational r.val (parabolicPrincipalSubgroup_le F p₀ hP)).symm⟩
    change f (j.lift Q (r.val * u) * x) = f (j.lift Q u * x)
    rw [map_mul, mul_assoc, hΛ _ hr])
  have hF : Continuous F₀ :=
    (LeftCosetSpace.continuous_iff Γ).mpr (hf.comp ((j.isLift Q).continuous.mul continuous_const))
  have he : (fun y : X[Q] => f (j.lift Q (Quotient.out y) * x)) = F₀ :=
    funext fun y => congrArg F₀ (Quotient.out_eq y)
  have hInt : Integrable (fun y : X[Q] => f (j.lift Q (Quotient.out y) * x)) ν := by
    rw [he]
    exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInv (y : X[Q]) : j.constantTerm Q f (j.lift Q (Quotient.out y) * x) = j.constantTerm Q f x :=
    hQinv _ ⟨_, rfl⟩ x
  change (∫ y : X[Q], f (j.lift Q (Quotient.out y) * x) -
    j.constantTerm Q f (j.lift Q (Quotient.out y) * x) ∂ν) = 0
  simp_rw [hInv]
  rw [integral_sub hInt (integrable_const _)]
  change j.constantTerm Q f x - (∫ _ : X[Q], j.constantTerm Q f x ∂ν) = 0
  simp

variable {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N))
  (R : StandardIndex F G fam.i fam.ν)
  (s : ∀ Q : StandardIndex F G fam.i fam.ν, CoverPositiveSplitSection fam π Q) (f : E → ℂ)

local notation "Qα" => fun α : R.val => fam.removeSimpleRoot R (Subtype.val α)
local notation "Param[" α "]" => ComplexCharacterParameter F (fam.P (Qα α))
private def missingRoot (α : R.val) : relativeRoots fam.i := ⟨α.val, (R.property α.property).1.1⟩

local notation "root[" α "]" => missingRoot R α
local notation "height" => adelicHeight F G rho

/-- If every maximal relative constant term of an automorphic function is a
sum of cuspidal components with negative complementary-coroot exponents, all
of these constant terms vanish. -/
def CoverNegativeMaximalConstantTermsStatement : Prop :=
  have := hπ
  have := hσ
  have := ‹IsTopologicalGroup E›
  0 < N → ∀ {K : Subgroup A}, IsIwasawaCompact (fam.p B₀) K →
  ∀ (Ki : Subgroup (InfiniteAdelicGroupPoints F G)), CompactIwasawa.IsMaximalCompact Ki →
  IsCoverAutomorphicFunctionOn hG hcalc π (j.coverCosetSubgroup R) Ki rho f →
  (∀ q : rationalSubgroup F G, q.val ∈ rationalImage F (fam.p R) → ∀ x, f (σ q * x) = f x) →
  ∀ (S : ∀ α : R.val, Finset Param[α]) (parts : ∀ α : R.val, Param[α] → E → ℂ),
  (∀ α, j.constantTerm (Qα α) f = ∑ mu ∈ S α, parts α mu) →
  (∀ α mu, mu ∈ S α →
    IsCoverAutomorphicFunctionOn hG hcalc π (j.coverCosetSubgroup (Qα α)) Ki rho (parts α mu) ∧
    j.IsCuspidalAlong (Qα α) (parts α mu) ∧ HasCoverSplitExponent (s (Qα α)).lift mu (parts α mu)) →
  (∀ α mu, mu ∈ S α → parts α mu ≠ 0 →
    pair fam.T (fam.realExponent (Qα α) mu) ((1 : ℝ) ⊗ₜ[ℤ] fam.coroots.coroot root[α]) < 0) →
  ∀ α : R.val, j.constantTerm (Qα α) f = 0

set_option maxHeartbeats 4400000 in
theorem coverNegativeMaximalConstantTerms : j.CoverNegativeMaximalConstantTermsStatement hπ hσ hG hcalc rho
    R s f := by
  intro hN K hK Ki hKi hf hRat S parts hsum hParts hneg
  let hQR (α : R.val) : Qα α ≤ R := (fam.removeSimpleRoot_lt R α.property).le
  let β (α : R.val) : relativeRoots fam.i := root[α]
  have hβQ (α : R.val) : (β α).val ∉ (Qα α).val := fun h => h.2.2 rfl
  have hins (α : R.val) : insert (β α).val (Qα α).val = R.val := fam.insert_removeSimpleRoot α.property
  have hKR := hK.of_range_le ((fam.le_iff_range_le B₀ R).mp (empty_subset _))
  let Auto := coverAutomorphicFunctionsOn hπ rho hN hG hcalc (j.coverCosetSubgroup R) Ki
  have hTerm (α : R.val) : j.constantTerm (Qα α) f ∈ Auto := by
    rw [hsum α]
    refine Auto.sum_mem fun mu hm => ?_
    have hp := (hParts α mu hm).1
    exact ⟨fun x hx => hp.1 x (j.coverCosetSubgroup_antitone hπ (hQR α) hx), hp.2⟩
  let g (α : R.val) := f - j.constantTerm (Qα α) f
  have hg (α : R.val) : g α ∈ Auto := Auto.sub_mem hf (hTerm α)
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  have hRf := (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).subset R.property
  let : Fintype R.val := hRf.fintype
  obtain ⟨rf, hrf, hdf⟩ := exists_coverAutomorphicDerivativeHeightBound hπ hG hcalc rho
    fam.connectedReductive hKi hN hf
  have hder (α : R.val) := exists_coverAutomorphicDerivativeHeightBound hπ hG hcalc rho
    fam.connectedReductive hKi hN (show IsCoverAutomorphicFunctionOn hG hcalc π (j.coverCosetSubgroup R) Ki rho
      (g α) from hg α)
  choose rg hrg hdg using hder
  let r := rf + ∑ α, rg α
  have hrSum : 0 ≤ ∑ α, rg α := Finset.sum_nonneg fun α _ => hrg α
  have hr : 0 ≤ r := add_nonneg hrf hrSum
  have hfR : rf ≤ r := le_add_of_nonneg_right hrSum
  have hgR (α : R.val) : rg α ≤ r :=
    (Finset.single_le_sum (f := rg) (fun α _ => hrg α) (Finset.mem_univ _)).trans (le_add_of_nonneg_left hrf)
  have hraise {a : ℝ} (ha : a ≤ r) {C : ℝ} (hC : 0 ≤ C) (x : E) :
      C * height (π x) ^ a ≤ C * height (π x) ^ r :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_adelicHeight F G rho hN _) ha) hC
  have hbase : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * height (π x) ^ r := by
    obtain ⟨C, hC, h⟩ := hdf 1
    refine ⟨C, hC, fun x => ?_⟩
    obtain ⟨t, ht⟩ := hf.2.1.2.1 x
    have he := h x
    rw [coverEnvelopingValue_of_slice hcalc hπ hf.2.1 1 ht, map_one, Module.End.one_apply, ht.apply_one] at he
    exact he.trans (hraise hfR hC x)
  have hAuto (α : R.val) : IsCoverAutomorphicFunctionOn hG hcalc π (j.coverCosetSubgroup R) Ki rho (g α) :=
    hg α
  have hCT (α : R.val) : j.constantTerm (Qα α) (g α) = 0 :=
    j.constantTerm_sub_own hπ hσ _ hf.2.1.1 (fun x hx => hf.1 x ((show Λ ≤ j.coverCosetSubgroup R from le_sup_left) hx))
  have hFibre : ∀ H₀ : RealCharacterDual F (fam.P R), ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
      hKR.height (π x) = H₀ → ‖f x‖ ≤ C := by
    apply coverRelativeFibreBound fam hπ hσ hK R hKR f hRat
    intro Φ hspan hΦR b B hB Ω hΩ hΩP Yf hYf
    let bound (φ : E → ℂ) (C : ℝ) := ∀ p : E, π p ∈ Ω → ∀ (a : intrinsicSubgroup F fam.T) (H : V fam.T),
      cocharacterFunctional H = characterLog F fam.T.toGrp a.val →
      (∀ α ∈ R.val, b ≤ normCharacter F fam.T α a) → (∀ φ ∈ Φ, |pair fam.T φ H| ≤ B) →
      ∀ t : E, π t = aG a → ∀ k : E, π k ∈ K → finite F G (π (p * t * k)) ∈ Yf → ‖φ (p * t * k)‖ ≤ C
    have hK' : IsCompact (π ⁻¹' (K : Set A)) := hπ.isProperMap.isCompact_preimage hK.isCompact
    have hPartBound (α : R.val) (mu : Param[α]) (hm : mu ∈ S α) :
        ∃ C : ℝ, 0 ≤ C ∧ bound (parts α mu) C := by
      by_cases hz : parts α mu = 0
      · exact ⟨0, le_rfl, by simp [bound, hz]⟩
      · obtain ⟨ha, hc, he⟩ := hParts α mu hm
        exact j.coverCuspidalExponentLineBound hπ hσ hG hcalc rho hN Ki hKi (Qα α) R (β α) (hβQ α)
          (hins α) Φ hspan hΦR b B hB Ω _ hΩ hK' hΩP Yf hYf (s (Qα α)) mu (parts α mu)
          ha hc he (hneg α mu hm hz)
    have hDiff (α : R.val) : ∃ C : ℝ, 0 ≤ C ∧ bound (f - g α) C := by
      choose! C hC hBd using hPartBound α
      refine ⟨∑ mu ∈ S α, C mu, Finset.sum_nonneg hC, ?_⟩
      rw [show f - g α = j.constantTerm (Qα α) f from sub_sub_cancel f _]
      intro p hp a H hH ha hΦ t ht k hk hx
      rw [hsum α, Finset.sum_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun mu hm => hBd mu hm p hp a H hH ha hΦ t ht k hk hx)
    apply j.coverRelativeChamberBound hπ hσ hG hcalc rho hN R Φ hspan b B hB Ω _ hΩ hK' hΩP Yf hYf
      f g r hr hbase hDiff (fun α => (hAuto α).2.1) (fun α => (hAuto α).1) hCT
    intro α w
    obtain ⟨C, hC, h⟩ := hdg α (adelicDirectionalWordEnveloping hG w)
    exact ⟨C, hC, fun x => (h x).trans (hraise (hgR α) hC x)⟩
  intro α
  exact j.coverNegativeExponentVanishing (hQR α) hKR (s (Qα α)) (β α) (S α) (parts α) f α.property
    (hsum α) (fun mu hm => (hParts α mu hm).2.2) (hneg α) hFibre

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
