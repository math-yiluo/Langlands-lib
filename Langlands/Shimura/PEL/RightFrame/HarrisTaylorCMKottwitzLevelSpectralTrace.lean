import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCohomologyTraceSum
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFullConstituentTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelCohomologyFinite
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSummandHeckeTrace

/-! # The trace formula on the cohomology of the ordinary automorphic level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open NumberField MeasureTheory Set
open Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.IsotypicTrace
open scoped Classical TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel KottwitzGlobal KottwitzReal LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem trace_cohomologyMap_eq_zero_of_subsingleton_coefficients
    {K 𝔩 A : Type*} [Group K] [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
    [AddCommGroup A] [Module ℂ A] [Subsingleton A]
    (pair : HarishChandraPair K 𝔩)
    {κ : Representation ℂ K A} {δ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ A}
    (T : coefficientIntertwiners κ δ κ δ) (i : ℕ) :
    LinearMap.trace ℂ _ (pair.cohomologyMap T i) = 0 := by
  let : Subsingleton (pair.cocycles κ δ i) :=
    ⟨fun a b => Subtype.ext (AlternatingMap.ext fun _ => Subsingleton.elim _ _)⟩
  let : Subsingleton (pair.cohomology κ δ i) :=
    (Submodule.Quotient.mk_surjective (pair.coboundaries κ δ i)).subsingleton
  have he : pair.cohomologyMap T i = 0 := Subsingleton.elim _ _
  rw [he, map_zero]

private theorem alternatingTrace_eq_of_hasSum
    {P : Type*} {d : ℕ} (a : P → Fin d → ℂ) (b : Fin d → ℂ)
    (g : P → ℂ) (c v : ℂ)
    (ha : ∀ i, HasSum (fun p => a p i) (b i)) (hg : HasSum g v)
    (hterm : ∀ p, ∑ i, (-1 : ℂ) ^ i.val * a p i = c * g p) :
    (∑ i, (-1 : ℂ) ^ i.val * b i) = c * v := by
  have hs (degrees : Finset (Fin d)) :
      HasSum (fun p => ∑ i ∈ degrees, (-1 : ℂ) ^ i.val * a p i)
        (∑ i ∈ degrees, (-1 : ℂ) ^ i.val * b i) := by
    induction degrees using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (hasSum_zero : HasSum (fun _ : P => (0 : ℂ)) 0)
    | insert i F hi ih =>
      simpa only [Finset.sum_insert hi] using ((ha i).mul_left ((-1 : ℂ) ^ i.val)).add ih
  have hv : HasSum (fun p => ∑ i, (-1 : ℂ) ^ i.val * a p i) (c * v) :=
    (funext hterm).symm ▸ hg.mul_left c
  exact (hs Finset.univ).unique hv

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [_root_.Algebra.IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) (harrisCMSection E (algebraMap L F) τ₀))
  (U : SmallCMLevel D)
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  {R : Type*} [CommRing R] (emb : R →+* ℂ) (w : LevelHeckeAlgebra R (inverseOpposite U.obj).subgroup)

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "G₁" => normOne D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "J" => (inverseOpposite U.obj).openSubgroup
local notation "hJ" => (inverseOpposite U.obj).isCompact
local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C
local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Wχ" => D.coefficientCharacterVectors C z χ₊⁻¹ ρ
local notation "κχ" => D.coefficientCharacterKAction C z χ₊⁻¹ hz ρ
local notation "δχ" => D.coefficientCharacterLieAction C z χ₊⁻¹ had ρ
local notation "Auto" => D.automorphicCharacterForms C z χ₊
local notation "AutoLevel" => Langlands.fixedVectors (R := ℂ) (V := Auto)
  (D.automorphicCharacterFiniteAction C z χ₊) (J).toSubgroup
local notation "κa" => D.automorphicCharacterLevelKAction C z χ₊ hz (J).toSubgroup
local notation "δa" => D.automorphicCharacterLevelLieAction C z χ₊ had (J).toSubgroup
local notation "Pair" => D.archimedeanPair C
local notation "Dg" => Fin (2 * ((r + 1) - 1) + 1)

private local instance : AddCommGroup AutoLevel := @Submodule.addCommGroup ℂ Auto _ _ _ (AutoLevel)
private local instance : Module ℂ AutoLevel := @Submodule.module ℂ Auto _ _ _ (AutoLevel)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  [T2Space (QuotientPoints D.rationalInvolution)]
  [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)] [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  (S : QuotientSpectrum D.rationalInvolution μH ν hν) (hχ : Continuous χ)
  (hsm : ∀ P : S.summands, HasMultiplierOneSmoothImages D C
    (multiplierOneMatrixAction D C
      (quotientLevelSummandRealAction D.rationalInvolution μH ν hν S P (inverseOpposite U.obj).openSubgroup)))

local notation "V₂" => Lp ℂ 2 ν
local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "NA(" P ")" => cmHarrisAutomorphicSpectralSummand D C U χ μH ν hν S hχ hsm P
local notation "κN(" P ")" => cmHarrisAutomorphicSpectralSummandCompact D C U χ μH ν hν S hχ hsm P
local notation "δN(" P ")" => cmHarrisAutomorphicSpectralSummandLie D C U χ μH ν hν S hχ hsm P
local notation "T(" P ")" => cmHarrisAutomorphicSpectralSummandHecke D C U χ emb w μH ν hν S P hχ hsm
local notation "traceAt(" P "," i ")" => LinearMap.trace ℂ _
  ((Pair).cohomologyMap (tensorRightCoefficientIntertwiners κχ δχ (T(P))) i)
local notation "traceLevel(" i ")" => LinearMap.trace ℂ _ ((Pair).cohomologyMap
  (tensorRightCoefficientIntertwiners κχ δχ (cmHarrisAutomorphicLevelHecke D C U χ emb w)) i)

private local instance (P : S.summands) : AddCommGroup (NA(P)) :=
  @Submodule.addCommGroup ℂ AutoLevel _ _ _ (NA(P))
private local instance (P : S.summands) : Module ℂ (NA(P)) :=
  @Submodule.module ℂ AutoLevel _ _ _ (NA(P))

omit [IsScalarTower ℚ F A] [Module.Finite K W]
  [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)]
  [μH.IsHaarMeasure] [μH.IsMulRightInvariant] in
private theorem spectralTrace_eq_zero_of_inf_levelFixed_eq_bot (P : S.summands)
    (hP : P.val ⊓ quotientLevelFixed σ μH ν hν (J).toSubgroup = ⊥) (i : ℕ) :
    traceAt(P,i) = 0 := by
  let j := D.kottwitzAutomorphicL2 C χ ν
  let f := cmHarrisAutomorphicToSmoothSpectralSummand D C U χ μH ν hν S P hχ hsm
  let e := cmHarrisSmoothLevelSpectralHilbertEquiv D C χ J μH ν hν S P hJ hχ (hsm P)
  have hzero (a : NA(P)) : a = 0 := by
    have he := cmHarrisSmoothLevelSpectralHilbertEquiv_coe D C χ J μH ν hν S P hJ hχ (hsm P) (f.val a)
    have hf := cmHarrisAutomorphicToSmoothLevelFinite_L2 D C U χ μH ν hν a.val
    have hj : (e (f.val a)).val.val = j a.val.val := he.trans hf
    have hm : j a.val.val ∈ P.val ⊓ quotientLevelFixed σ μH ν hν (J).toSubgroup :=
      hj ▸ (e (f.val a)).val.prop
    apply Subtype.ext
    apply Subtype.ext
    apply D.kottwitzAutomorphicL2_injective C χ ν
    change j a.val.val = j (0 : Auto)
    rw [map_zero]
    exact (Submodule.mem_bot ℂ).mp (hP ▸ hm)
  let : Subsingleton (NA(P)) := ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  let : Subsingleton (NA(P) ⊗[ℂ] Wχ) := inferInstance
  exact trace_cohomologyMap_eq_zero_of_subsingleton_coefficients (A := NA(P) ⊗[ℂ] Wχ)
    (Pair) (tensorRightCoefficientIntertwiners κχ δχ (T(P))) i

variable (μ₁ : Measure (normOne D.rationalInvolution)) [μ₁.IsHaarMeasure]
  (μf : Measure (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)) [μf.IsHaarMeasure]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1400000 in
private theorem spectralAlternatingTrace_eq_summandGeometricTerm
    (hD : D.IsDivision) (hG : IsConnectedReductive D.rationalGroupScheme)
    (fInf : TestFunction σ χ) (N : ℕ) (hN : 0 < N)
    (hCoeff : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hcov : IsCentrallyCovariant D fInf)
    (htrace : ∀ Q : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter σ Q.linearAction χ⁻¹ →
      Q.HasTrace μ₁ fInf.toFun (eulerPoincare D C ρ Q / (N : ℂ)))
    (hvol : μf ((inverseOpposite U.obj).openSubgroup : Set Gf) = 1)
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (Y : V₂ →L[ℂ] V₂)
    (hY : ∀ x, Y x = ∫ g, compactFiniteTest σ χ (J).toSubgroup emb (J).isOpen hJ w.val g •
      π ((1, g) : H) x ∂μf)
    (P : S.summands) :
    (∑ i : Dg, (-1 : ℂ) ^ i.val * traceAt(P,i.val)) =
      (N : ℂ) * summandGeometricTerm D μH ν hν J fInf emb hJ w S P := by
  let g := summandGeometricTerm D μH ν hν J fInf emb hJ w S P
  change _ = (N : ℂ) * g
  by_cases hP : P.val ⊓ quotientLevelFixed σ μH ν hν (J).toSubgroup = ⊥
  · have hgeo0 : g = 0 := traceCompression_eq_zero_of_inf_levelFixed_eq_bot emb J hJ fInf w S P hP
    calc
      _ = 0 := Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ <|
        spectralTrace_eq_zero_of_inf_levelFixed_eq_bot D C U ρ χ emb w μH ν hν S hχ hsm P hP i.val
      _ = (N : ℂ) * g := (mul_eq_zero_of_right _ hgeo0).symm
  have hc : Continuous ((χ⁻¹ : Subgroup.center ((σ).Points ℝ) →* ℂˣ) :
      Subgroup.center ((σ).Points ℝ) → ℂˣ) :=
    (continuous_inv : Continuous (Inv.inv : ℂˣ → ℂˣ)).comp hχ
  have hderiv : ∃ s, HasDerivAt
      (fun t => (χ⁻¹ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0 :=
    exists_hasDerivAt_scalarCharacter σ χ⁻¹ hc
  obtain ⟨s, hs⟩ := hderiv
  let α : G₁ →* (V₂ →L[ℂ] V₂) := quotientRealAction σ μH ν hν
  let Pj : Submodule ℂ V₂ := P.val ⊓ quotientLevelFixed σ μH ν hν (J).toSubgroup
  have hW : ∃ W : Submodule ℂ V₂, W ≤ Pj ∧ W ≠ ⊥ ∧ IsClosed (W : Set V₂) ∧
      (∀ a : G₁, ∀ x ∈ W, α a x ∈ W) ∧
      (∀ M : Submodule ℂ V₂, M ≤ W → IsClosed (M : Set V₂) →
        (∀ a : G₁, ∀ x ∈ M, α a x ∈ M) → M = ⊥ ∨ M = W) :=
    @exists_irreducible_real_le_summand A _ _ _ σ μH ν hν
      (inferInstanceAs (T2Space H)) (inferInstanceAs (LocallyCompactSpace H))
      (inferInstanceAs (SecondCountableTopology H)) (inferInstanceAs (DiscreteTopology Λ))
      (inferInstanceAs μH.IsHaarMeasure) (inferInstanceAs (CompactSpace (LeftQuotient Λ)))
      (inferInstanceAs (SecondCountableTopology Gf)) (inferInstanceAs (LocallyCompactSpace Gf))
      J hJ μ₁ _ μf _ hvol hμ S P hP
  obtain ⟨V₀, hV₀, hVnz, hVclosed, hVinv, hVirr⟩ := hW
  let : CompleteSpace V₀ := hVclosed.completeSpace_coe
  have hunit : ∃ v : V₀, ‖v‖ = 1 := @exists_norm_eq_one_of_ne_bot V₂ _ _ V₀ hVnz
  obtain ⟨v₀, hv₀⟩ := hunit
  have hWP : V₀ ≤ P.val := hV₀.trans inf_le_left
  have hWJ : V₀ ≤ quotientLevelFixed σ μH ν hν (J).toSubgroup := hV₀.trans inf_le_right
  let Q : RealRepresentation.{0, 0, 0, 0} D C :=
    fullRealRepresentationAtLevel D C χ⁻¹ s μH ν hν J hJ V₀ hWJ hVnz hVinv hVirr hc hs
  let m : ℂ := multiplicityTrace S P V₀ hVinv hVirr v₀ hv₀ Y
  have hT (i : ℕ) : traceAt(P,i) = (Module.finrank ℂ (relativeCohomology D C ρ Q i) : ℂ) * m :=
    cmHarrisAutomorphicSpectralSummand_heckeTrace_eq_mul D C U χ emb w μH ν hν S P hχ hsm
      μ₁ μf hvol hμ V₀ hWP hWJ hVnz hVinv hVirr
      v₀ hv₀ s hc hs ρ hD hCoeff Y hY i
  have hsum : (∑ i : Dg, (-1 : ℂ) ^ i.val * traceAt(P,i.val)) = eulerPoincare D C ρ Q * m := by
    simp only [hT, ← mul_assoc, ← Finset.sum_mul, eulerPoincare]
    exact congrArg (· * m) (Fin.sum_univ_eq_sum_range
      (fun i => (-1 : ℂ) ^ i * (Module.finrank ℂ (relativeCohomology D C ρ Q i) : ℂ)) _)
  have hGtr := fullConstituentTraceComparison D C μH ν hν J fInf emb hJ w S P V₀
    hVinv hVirr v₀ hv₀ Y (fun Q => eulerPoincare D C ρ Q / (N : ℂ)) hG hc hcov
    μ₁ μf hμ htrace hY hV₀ hVnz s hs
  rw [hsum]
  by_cases hcenter : HasNormOneCentralCharacter D μH ν hν V₀ χ⁻¹
  · have hval : g = eulerPoincare D C ρ Q / (N : ℂ) * m := (hGtr.2 hcenter).2
    rw [hval]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    let ep := eulerPoincare D C ρ Q
    have hnormalize : (N : ℂ) * (ep / (N : ℂ)) = ep := by
      rw [div_eq_mul_inv, mul_left_comm (N : ℂ) ep, mul_inv_cancel₀ hN0, mul_one]
    change ep * m = (N : ℂ) * ((ep / (N : ℂ)) * m)
    rw [← mul_assoc, hnormalize]
  · have hval : g = 0 := hGtr.1 hcenter
    have hc0 (i : ℕ) : Module.finrank ℂ (relativeCohomology D C ρ Q i) = 0 := by
      let : Subsingleton (relativeCohomology D C ρ Q i) :=
        relativeCohomology_fullRealRepresentationAtLevel_subsingleton D C μH ν hν J (χ := χ) hJ V₀
          hVinv hVirr ρ hWJ hVnz hc s hs hCoeff hcenter i
      exact Module.finrank_zero_of_subsingleton
    simp only [hval, eulerPoincare, hc0, Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_mul]

omit [IsScalarTower ℚ F A]
  [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)]
  [μH.IsHaarMeasure] [μH.IsMulRightInvariant] in
private theorem levelTrace_hasSum_of_spectralDecomposition (hD : D.IsDivision) (i : ℕ) :
    HasSum (fun P : S.summands => traceAt(P,i)) (traceLevel(i)) := by
  let d := cmHarrisAutomorphicSpectralDecomposition D C U χ μH ν hν S hχ hsm hD
  let : Module.Finite ℂ D.complexLieAlgebra := D.finite_complexLieAlgebra
  let : Module.Finite ℂ ((Pair).tensorCohomology κa δa κχ δχ i) :=
    finite_cmHarrisAutomorphicCharacterLevelCohomology D C U ρ χ₊ hD i
  exact trace_tensorCohomology_hasSum_of_locallyFiniteDecomposition
    (A := AutoLevel) (E := Wχ) (T := S.summands) (V := fun P => NA(P))
    (κ := κa) (δ := δa) (κT := fun P => κN(P)) (δT := fun P => δN(P)) (Pair) d κχ δχ
    (cmHarrisAutomorphicLevelHecke D C U χ emb w) (fun P => T(P)) i (fun _ _ => rfl)

include hν S hχ hsm in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 450000 in
/-- The alternating trace of the finite test on the fixed-character ordinary level
is the trace of the product test multiplied by the real trace normalization. -/
theorem cmHarrisAutomorphicLevel_heckeTrace_eq_geometricValue
    (hD : D.IsDivision) (hG : IsConnectedReductive D.rationalGroupScheme)
    (fInf : TestFunction σ χ) (N : ℕ) (hN : 0 < N)
    (hCoeff : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hcov : IsCentrallyCovariant D fInf)
    (htrace : ∀ Q : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter σ Q.linearAction χ⁻¹ →
      Q.HasTrace μ₁ fInf.toFun (eulerPoincare D C ρ Q / (N : ℂ)))
    (hvol : μf ((inverseOpposite U.obj).openSubgroup : Set Gf) = 1)
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (Γ : GeometricSide σ μH fInf.toFun (fun y => emb (w.val (y : _)))) :
    (∑ i : Dg, (-1 : ℂ) ^ i.val * traceLevel(i.val)) = (N : ℂ) * Γ.value := by
  let fTest := compactQuotientTest σ χ (J).toSubgroup emb (J).isOpen hJ fInf w.val
  let B := quotientIntegratedAction σ μH ν hν fTest
  let g (P : S.summands) := summandGeometricTerm D μH ν hν J fInf emb hJ w S P
  have hΓ : Γ.value = operatorTrace B :=
    D.geometricValue_eq_compactQuotientTrace μH ν hν hG fInf emb J hJ w.val Γ
  have hB : IsTraceClass B := D.isTraceClass_compactQuotientTest μH ν hν hG fInf emb J hJ w.val
  have hgeom : HasSum g Γ.value := hΓ.symm ▸ (S.trace_hasSum B hB).2
  let b : Gf → ℂ := compactFiniteTest σ χ (J).toSubgroup emb (J).isOpen hJ w.val
  let act (g : Gf) : V₂ →L[ℂ] V₂ := π ((1, g) : H)
  have hex : ∃ Y : V₂ →L[ℂ] V₂, ∀ x : V₂, Y x = ∫ g : Gf, b g • act g x ∂μf :=
    exists_finiteIntegratedOperator D μH ν hν J χ (R := R) emb hJ w.val μf
  obtain ⟨Y, hY⟩ := hex
  have hterm (P : S.summands) :
      (∑ i : Dg, (-1 : ℂ) ^ i.val * traceAt(P,i.val)) = (N : ℂ) * g P :=
    spectralAlternatingTrace_eq_summandGeometricTerm D C U ρ χ emb w μH ν hν S hχ hsm
      μ₁ μf hD hG fInf N hN hCoeff hcov htrace hvol hμ Y hY P
  exact alternatingTrace_eq_of_hasSum
    (fun P (i : Dg) => traceAt(P,i.val)) (fun i => traceLevel(i.val)) g (N : ℂ) Γ.value
    (fun i => levelTrace_hasSum_of_spectralDecomposition D C U ρ χ emb w μH ν hν S hχ hsm hD i.val)
    hgeom hterm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
