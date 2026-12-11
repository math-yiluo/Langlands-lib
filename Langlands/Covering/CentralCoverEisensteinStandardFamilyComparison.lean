import Langlands.Covering.CentralCoverEisensteinFamilyRegularComparison
import Langlands.Covering.CentralCoverEisensteinStandardContinuationComparison
import Langlands.Covering.CentralCoverIntertwiningMeromorphicContinuation
import Langlands.Covering.CentralCoverTorusFunctionalEquation

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Multiplicative Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme.RealTorusSpace

universe u v w z

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I Q : StandardIndex F G fam.i fam.ν}
  [Mono fam.i.hom.hom.left] [Fintype (relativeWeylGroup fam.i)]
  [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  [Mono (CommGroupScheme.groupHom (fam.f Q)).hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts fam π σ) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {K : Subgroup (AdelicGroupPoints F G)} (hKI : IsIwasawaCompact (fam.p I) K)
  (hKQ : IsIwasawaCompact (fam.p Q) K) (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  (w : normalizerPoints fam.i) (c : fam.M Q ⟶ fam.M I) (proj : fam.P Q ⟶ fam.M Q)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.affineP StandardParabolicFamily.affineU StandardParabolicFamily.closedU
  StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "jR[" J "]" => j.representedRadicalLift J
local notation "wW" => (QuotientGroup.mk w : relativeWeylGroup fam.i)
local notation "wp" => weylParameter (fam.l I) c proj
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "r[" J "]" => fam.rootPresentation J
set_option quotPrecheck false in
local notation "hA[" J "]" => (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1

private theorem comparisonCoefficientDomain {X : Type*} [AddCommGroup X] [Module ℂ X]
    {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] X) {Index : Type*} [Fintype Index]
    {f : Index → X → ℂ} {D : Set X} (hf : ∀ i, IsMeromorphicInCoordinatesOn (f i) D) :
    ∃ B : Set (Fin n → ℂ), IsOpen B ∧ Dense B ∧
      ∀ i, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => f i (e s)) B := by
  let B := ⋂ _ : Index, e ⁻¹' D
  have hBo : IsOpen B := isOpen_iInter_of_finite fun i => ((hf i).2 n e).1
  have hBd : Dense B := dense_iInter_of_isOpen (fun i => ((hf i).2 n e).1) fun i => ((hf i).2 n e).2.1
  exact ⟨B, hBo, hBd, fun i => ((hf i).2 n e).restrict_domain hBo hBd (iInter_subset (fun _ => e ⁻¹' D) i)⟩

private theorem comparisonMeromorphic_sum {Index : Type*} [Fintype Index] {n : ℕ}
    {S : Set (Fin n → ℂ)} {f : Index → (Fin n → ℂ) → ℂ} (hSo : IsOpen S) (hSd : Dense S)
    (hf : ∀ i, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (f i) S) :
    IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun x => ∑ i, f i x) S :=
  (IsMeromorphicOn.sum Finset.univ hSo hSd (fun i _ => hf i)).congr_domain fun x _ => by
    simp only [Finset.sum_apply]

private theorem comparisonTsum_sum {I X : Type*} [Fintype I] (c : I → ℂ) (f : I → X → ℂ)
    (hf : ∀ i, Summable (f i)) : (∑' x, ∑ i, c i * f i x) = ∑ i, c i * ∑' x, f i x := by
  rw [Summable.tsum_finsetSum fun i _ => (hf i).mul_left (c i)]
  simp only [tsum_mul_left]

private theorem le_sum_max_zero {Index : Type*} [Fintype Index] (q : Index → ℝ) (i : Index) :
    q i ≤ ∑ j, max (q j) 0 :=
  (le_max_left _ _).trans (Finset.single_le_sum (f := fun j => max (q j) 0)
    (fun j _ => le_max_right (q j) 0) (Finset.mem_univ i))

set_option maxHeartbeats 2300000 in
/-- The finite-family regular comparison for standard parabolics on a common
cover, with a compact admitting the minimal Iwasawa decomposition. -/
def CoverEisensteinStandardFamilyComparisonStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hπ
  have := hσ
  have := hKmin
  have := hN
  have := hrho
  fam.l Q ≫ proj = 𝟙 (fam.M Q) → IsWeylConjugation (fam.p I) (fam.l I) (fam.p Q) (fam.l Q) w.val c →
  (∀ α ∈ I.val, schemeWeylCharacterAction fam.i wW α ∈ Q.val) →
  (∀ α ∈ Q.val, schemeWeylCharacterAction fam.i wW⁻¹ α ∈ I.val) →
  IsMaximalCompactSubgroup F G K →
  CoverFamilyRegularComparison.{u, v, w, z} (fam.iU I) (fam.l I) r[I] hA[I] hT
    (fam.iU Q) (fam.l Q) r[Q] hA[Q] hT proj w.val c hKI hKQ π σ jR[I] jR[Q] rho hsmooth hcalc

set_option maxHeartbeats 9500000 in
theorem coverEisensteinStandardFamilyComparison : CoverEisensteinStandardFamilyComparisonStatement.{u, v, w, z}
    j hπ hσ hKI hKQ hKmin w c proj rho hN hrho hsmooth hcalc := by
  intro hproj hc hIQ hQI hKmax Ix _ φ b Db hφ hb EP DP hEP hEPreg Jx _ ψ coeff Dc hψ hcoeff hMreg R
  classical
  obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv fam.connectedReductive (fam.isCompatible I).parabolic
  let : IsIso c := hc.isIso
  obtain ⟨weyl, hweyl⟩ := exists_weylParameter_linearEquiv (fam.l I) (fam.l Q)
    (fam.isCompatible I).levi (fam.isCompatible Q).levi c proj hproj
  let eQ := e.trans weyl
  have heQ (s : Fin n → ℂ) : eQ s = wp (e s) := LinearMap.congr_fun hweyl (e s)
  have hMc (a : Ix) := coverIntertwiningMeromorphicContinuation F G (fam.P I) (fam.M I) (fam.U I)
    (fam.P Q) (fam.M Q) (fam.U Q) (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r[I] hA[I] hT
    (fam.p Q) (fam.iU Q) (fam.l Q) proj w.val c fam.connectedReductive (fam.isUnipotentRadical I)
    (fam.isCompatible Q).parabolic (fam.isUnipotentRadical Q) (fam.isCompatible Q).levi
    ((fam.isCompatible Q).levi.isIso_subgroupMultiplication_of_radical (fam.isUnipotentRadical Q)) hproj hc
    E π σ jR[I] jR[Q] hπ hσ (j.isLift_representedRadicalLift I) (j.isLift_representedRadicalLift Q)
    K hKI hKQ rho hsmooth hcalc (φ a) hKmax hrho (hφ a)
  choose k auxSection auxCoeff auxDomain hAux hAuxCoefficients hAuxRegular using hMc
  choose Rm hm using hAuxRegular
  have hComparison (a : Ix) : ∃ (f : (Fin n → ℂ) → E → ℂ) (U : Set (Fin n → ℂ)), IsOpen U ∧ Dense U ∧
      (∀ i, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => auxCoeff a i (e s)) U) ∧
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => f s g) U) ∧
      (∃ Rp, ∀ s, (r[I]).IsRegularParameter hA[I] hT Rp (e s) → f s = eisensteinSeries hKI π σ (φ a) (e s)) ∧
      ∃ Rq, ∀ s ∈ U, (r[Q]).IsRegularParameter hA[Q] hT Rq (wp (e s)) →
        f s = ∑ i, auxCoeff a i (e s) • eisensteinSeries hKQ π σ (auxSection a i) (wp (e s)) := by
    obtain ⟨B, hBo, hBd, hd⟩ := comparisonCoefficientDomain e (hAuxCoefficients a)
    obtain ⟨f, U, hUo, hUd, hUB, hf, hP, hQ⟩ := coverEisensteinStandardContinuationComparison
      j hπ hσ hKI hKQ hKmin w c proj rho hN hrho hsmooth hcalc e B (φ a) (auxSection a) (fun i s => auxCoeff a i (e s))
      hproj hc hIQ hQI hKmax (hφ a) (hAux a) hBo hBd hd ⟨Rm a, fun s hs => hm a (e s) hs⟩
    exact ⟨f, U, hUo, hUd, (fun i => (hd i).restrict_domain hUo hUd hUB), hf, hP, hQ⟩
  choose Ev U hUo hUd hUcoeff hUmer hP hQ using hComparison
  choose Rp hp using hP
  choose Rq hq using hQ
  obtain ⟨B, hBo, hBd, hb'⟩ := comparisonCoefficientDomain e hb
  obtain ⟨C, hCo, hCd, hcoeff'⟩ := comparisonCoefficientDomain e hcoeff
  let S := (e ⁻¹' DP ∩ B) ∩ (C ∩ ⋂ a, U a)
  have hDPo := ((hEP 1).2 n e).1
  have hDPd := ((hEP 1).2 n e).2.1
  have hS'o : IsOpen (C ∩ ⋂ a, U a) := hCo.inter (isOpen_iInter_of_finite hUo)
  have hSo : IsOpen S := (hDPo.inter hBo).inter hS'o
  have hSd : Dense S := (hDPd.inter_of_isOpen_right hBd hBo).inter_of_isOpen_right
    (hCd.inter_of_isOpen_left (dense_iInter_of_isOpen hUo hUd) hCo) hS'o
  have hU (s : Fin n → ℂ) (hs : s ∈ S) (a : Ix) : s ∈ U a := mem_iInter.mp hs.2.2 a
  obtain ⟨Rpg, hpg⟩ := hEPreg
  obtain ⟨Rmg, hmg⟩ := hMreg
  let Tp := ∑ a, max (max (Rp a) (Rm a)) 0
  let Lp := max (max Rpg Rmg) Tp
  have hpBound (a : Ix) : max (Rp a) (Rm a) ≤ Lp :=
    (le_sum_max_zero (fun a => max (Rp a) (Rm a)) a).trans (le_max_right _ _)
  have hPpatch := (r[I]).isOpen_regularParameter_inCoordinates hA[I] hT Lp e
  have hPpatchNe := (r[I]).nonempty_regularParameter_inCoordinates hA[I] hT Lp e
  have hEeq (s : Fin n → ℂ) (hs : s ∈ S) (g : E) :
      EP (e s) g = ∑ a, b a (e s) * Ev a s g := by
    have hmer := comparisonMeromorphic_sum hSo hSd fun a =>
      ((hb' a).mul (hUmer a g)).restrict_domain hSo hSd (fun x hx => ⟨hx.1.2, hU x hx a⟩)
    have heq := ((hEP g).2 n e).eqOn_of_eqOn_open hmer hPpatch hPpatchNe (fun x hx => by
      have hreg (t : ℝ) (ht : t ≤ Lp) : (r[I]).IsRegularParameter hA[I] hT t (e x) :=
        fun α hα => ht.trans_lt (hx.1 α hα)
      change EP (e x) g = ∑ a, b a (e x) * Ev a x g
      rw [hpg _ (hreg Rpg ((le_max_left _ _).trans (le_max_left _ _))) g]
      exact Finset.sum_congr rfl fun a _ => by rw [hp a x (hreg _ ((le_max_left _ _).trans (hpBound a)))])
    exact heq ⟨hs.1.1, hs⟩
  have hMeq (s : Fin n → ℂ) (hs : s ∈ S) (g : E) :
      (∑ a, b a (e s) * ∑ i, auxCoeff a i (e s) * auxSection a i g) = ∑ i, coeff i (e s) * ψ i g := by
    have hLocal (a : Ix) := comparisonMeromorphic_sum (hUo a) (hUd a) fun i =>
      (hUcoeff a i).mul_const (auxSection a i g)
    have hSum := comparisonMeromorphic_sum hSo hSd fun a =>
      ((hb' a).mul (hLocal a)).restrict_domain hSo hSd (fun x hx => ⟨hx.1.2, hU x hx a⟩)
    have hGiven := comparisonMeromorphic_sum hCo hCd fun i => (hcoeff' i).mul_const (ψ i g)
    have heq := hSum.eqOn_of_eqOn_open hGiven hPpatch hPpatchNe (fun x hx => by
      have hreg (t : ℝ) (ht : t ≤ Lp) : (r[I]).IsRegularParameter hA[I] hT t (e x) :=
        fun α hα => ht.trans_lt (hx.1 α hα)
      change (∑ a, b a (e x) * ∑ i, auxCoeff a i (e x) * auxSection a i g) = ∑ i, coeff i (e x) * ψ i g
      rw [← hmg _ (hreg Rmg ((le_max_right _ _).trans (le_max_left _ _))) g]
      exact Finset.sum_congr rfl fun a _ => by rw [hm a (e x) (hreg _ ((le_max_right _ _).trans (hpBound a))) g])
    exact heq ⟨hs, hs.2.1⟩
  have hSummable {f : E → ℂ} (hf : IsCoverAutomorphicFunctionOn hsmooth hcalc π
      (parabolicCoverSubgroup σ (fam.iU Q) (fam.l Q) jR[Q]) Kinf rho f) :=
    exists_regular_summable_parameterTwist r[Q] hA[Q] hT fam.connectedReductive (fam.isUnipotentRadical Q)
      hπ hσ (j.isLift_representedRadicalLift Q) hKQ rho hf.1 hf.2.2.2.2
  choose Rψ hRψ using fun i => hSummable (hψ i)
  let Id := Σ a : Ix, Fin (k a)
  choose Raux hRaux using fun i : Id => hSummable (hAux i.1 i.2)
  let Tq := ∑ a, max (Rq a) 0
  let Tψ := ∑ i, max (Rψ i) 0
  let Taux := ∑ i : Id, max (Raux i) 0
  let Lq := max (max R Tq) (max Tψ Taux)
  let O := S ∩ {s | (r[Q]).IsRegularParameter hA[Q] hT Lq (eQ s)}
  have hQo := (r[Q]).isOpen_regularParameter_inCoordinates hA[Q] hT Lq eQ
  have hQne := (r[Q]).nonempty_regularParameter_inCoordinates hA[Q] hT Lq eQ
  refine ⟨n, e, O, hSo.inter hQo, (hSd.inter_open_nonempty _ hQo hQne).mono (fun s hs => ⟨hs.2, hs.1⟩),
    fun s hs => ?_⟩
  let lam := wp (e s)
  have hsreg : (r[Q]).IsRegularParameter hA[Q] hT Lq (eQ s) := hs.2
  have hreg (t : ℝ) (ht : t ≤ Lq) : (r[Q]).IsRegularParameter hA[Q] hT t lam :=
    fun α hα => ht.trans_lt ((heQ s ▸ hsreg) α hα)
  refine ⟨hreg R ((le_max_left _ _).trans (le_max_left _ _)), fun g => ?_⟩
  rw [hEeq s hs.1 g]
  let twist (f : E → ℂ) (x : ParabolicRationalCosets F (fam.p Q)) := parameterTwist hKQ π f lam (σ x.out * g)
  have hsumQ (i : Jx) : Summable (twist (ψ i)) :=
    hRψ i lam (hreg _ ((le_sum_max_zero Rψ i).trans ((le_max_left _ _).trans (le_max_right _ _)))) g
  have hsumAux (a : Ix) (i : Fin (k a)) : Summable (twist (auxSection a i)) :=
    hRaux ⟨a, i⟩ lam (hreg _ ((le_sum_max_zero Raux ⟨a, i⟩).trans ((le_max_right _ _).trans (le_max_right _ _)))) g
  let combined (a : Ix) (x : ParabolicRationalCosets F (fam.p Q)) := ∑ i, auxCoeff a i (e s) * twist (auxSection a i) x
  have hsum_combined (a : Ix) : Summable (combined a) :=
    summable_sum (fun i _ => (hsumAux a i).mul_left (auxCoeff a i (e s)))
  calc
    (∑ a, b a (e s) * Ev a s g) = ∑ a, b a (e s) * (∑' x, combined a x) := by
      refine Finset.sum_congr rfl fun a _ => congrArg (fun y : ℂ => b a (e s) * y) ?_
      rw [hq a s (hU s hs.1 a) (hreg _ ((le_sum_max_zero Rq a).trans ((le_max_right _ _).trans (le_max_left _ _))))]
      simpa only [eisensteinSeries, combined, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        (comparisonTsum_sum (fun i => auxCoeff a i (e s)) (fun i => twist (auxSection a i)) (hsumAux a)).symm
    _ = ∑' x, ∑ a, b a (e s) * combined a x := (comparisonTsum_sum _ _ hsum_combined).symm
    _ = ∑' x, ∑ i, coeff i (e s) * twist (ψ i) x := by
      apply tsum_congr
      intro x
      simp only [combined, twist, parameterTwist, ← mul_assoc, ← Finset.sum_mul]
      rw [hMeq s hs.1]
    _ = _ := comparisonTsum_sum _ _ hsumQ

end Langlands.Covering.CentralCover
