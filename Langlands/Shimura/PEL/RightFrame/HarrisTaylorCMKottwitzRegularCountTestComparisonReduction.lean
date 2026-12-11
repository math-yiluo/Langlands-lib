import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAwayCountTest
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCountReflexExponent
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzNonregularVanishing
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularFibreSumsComparison
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricQuotientExistence

/-! # Reduction of the regular comparison at the conjugated reflex embedding -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.GroupScheme Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzReal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open private productRightInvariantFactors_of_map from
  Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricQuotientExistence

attribute [local instance] finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀))
  {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

include C in
omit [IsScalarTower ℚ K A] in
/-- Identify the split Haar normalization and its local right invariance. -/
private theorem splitAmbientHaar (hD : D.IsDivision) (p : ℕ) [Fact p.Prime]
    (J : CompactOpenLevel Gf)
    {Lp : Subgroup ((σ).Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
    {Ka : Subgroup ((σ).PrimeToPoints p)}
    (hsplit : J.subgroup.map ((σ).finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap ((σ).dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Ka)
    (μreal : Measure G₁) [μreal.IsHaarMeasure]
    (μbase : Measure ((σ).Points (FiniteCompletion ℚ (rationalPrimePlace p)))) [μbase.IsHaarMeasure]
    (μaway : Measure ((σ).PrimeToPoints p)) [μaway.IsHaarMeasure]
    (hp : μbase (Lp : Set _) = 1) (ha : μaway (Ka : Set _) = 1) :
    IsProductHaar σ μreal J.subgroup
      (realFiniteAmbientMeasure μreal (splitFiniteAmbientMeasure p μbase μaway)) ∧
      μbase.IsMulRightInvariant := by
  let e := localSplit p σ
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : LocallyCompactSpace (QuotientPoints σ) := quotientPoints_locallyCompactSpace D C
  let : SecondCountableTopology (QuotientPoints σ) :=
    (quotientPoints_polishSpace D C).toSecondCountableTopology
  let : LocallyCompactSpace (G₁ × Gf) := inferInstanceAs (LocallyCompactSpace (QuotientPoints σ))
  let : SecondCountableTopology (G₁ × Gf) :=
    inferInstanceAs (SecondCountableTopology (QuotientPoints σ))
  let : LocallyCompactSpace Gf := (isOpenQuotientMap_snd (X := G₁)).locallyCompactSpace
  let : SecondCountableTopology Gf := (isEmbedding_prodMkRight (1 : G₁)).secondCountableTopology
  let Gp := (σ).Points (FiniteCompletion ℚ (rationalPrimePlace p))
  let Ga := (σ).PrimeToPoints p
  let : LocallyCompactSpace (Gp × Ga) :=
    e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : LocallyCompactSpace Gp := (isOpenQuotientMap_fst (Y := Ga)).locallyCompactSpace
  let : LocallyCompactSpace Ga := (isOpenQuotientMap_snd (X := Gp)).locallyCompactSpace
  let : SecondCountableTopology Gp :=
    (e.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft (1 : Ga))).secondCountableTopology
  let : SecondCountableTopology Ga :=
    (e.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight (1 : Gp))).secondCountableTopology
  let : SigmaFinite μaway := sigmaFinite_of_locallyFinite
  have hprod :
      IsProductHaar σ μreal J.subgroup
        (realFiniteAmbientMeasure μreal (splitFiniteAmbientMeasure p μbase μaway)) :=
    productHaarMeasure_eq_split D C hD p μreal J hsplit μbase μaway hp ha ▸
      (productHaarMeasure D C hD μreal J.subgroup J.openSubgroup.isOpen J.isCompact).2
  let r : G₁ × Gf ≃ₜ* QuotientPoints σ := ⟨MulEquiv.refl _, continuous_id, continuous_id⟩
  let μf := splitFiniteAmbientMeasure p μbase μaway
  let : μf.IsHaarMeasure := e.symm.isHaarMeasure_map (μbase.prod μaway)
  let : (Measure.map r (μreal.prod μf)).IsMulRightInvariant := hprod.isMulRightInvariant
  let : (Measure.map e.symm (μbase.prod μaway)).IsMulRightInvariant :=
    (productRightInvariantFactors_of_map r μreal μf).2
  exact ⟨hprod, (productRightInvariantFactors_of_map e.symm μbase μaway).1⟩

set_option maxHeartbeats 2400000 in
/-- The regular comparison follows from geometric regrouping, the
commutative-centralizer sign formula, the real ellipticity criterion, and
the compatibility of Hasse multiplicities, local models and extension Haar measures. -/
abbrev CMHarrisKottwitzRegularCountTestComparisonReductionStatement : Prop :=
  HarrisKottwitzRegularGeometricSideStatement D →
  CommutativeCentralizerSignStatement.{0, 0, 0, 0} →
  (∀ γ, IsRegularRational D γ →
    (KottwitzPointCount.IsElliptic D γ ↔ KottwitzReal.IsElliptic D C ((σ).diagonalPoints ℝ γ))) →
  (∀ γ ζ, IsRegularRational D γ → (σ).IsGeometricallyConjugate γ ζ →
    relativeHasseMultiplicity D ζ = relativeHasseMultiplicity D γ) →
  (∀ (p : ℕ) [Fact p.Prime], IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
      (θ : ℂ →+* PadicAlgCl p) (j : ℕ), 0 < j →
    ∀ T : TestDatum.{0, 0, 0, 0} c (countReflexEmbedding θ) C.hodgeFunction
      (countReflexExponent θ C.distinguishedEmbedding C.hodgeFunction j),
    (∀ γ, IsRegularRational D γ →
      RegularFibreInnerFormModels T ((σ).diagonalPoints (BaseField p) γ)) ∧
    (letI := T.extension.localData.topology
     letI := T.extension.localData.valuativeRel
     letI := T.extension.localData.localField
     ∀ (μext : Measure T.ExtensionPoints) [μext.IsHaarMeasure],
       μext (T.extensionSubgroup : Set T.ExtensionPoints) = 1 → μext.IsMulRightInvariant)) →
  CMHarrisKottwitzRegularCountTestComparisonStatement D C ρ

omit [Module.Finite Kcoeff Vcoeff] in
set_option maxHeartbeats 4200000 in
theorem regularCountTestComparisonReduction :
    CMHarrisKottwitzRegularCountTestComparisonReductionStatement D C ρ := by
  classical
  intro hgeometric hsign hEll hmul hlocal hD hrank _ p hpPrime hunr c U V _ Kaway Kfinite
    hsplit θ j hj jReflex T B hmatch ℓ lam ι s weights
  let : Algebra Kcoeff ℂ :=
    (ι.comp (algebraMap Kcoeff (FiniteCompletion Kcoeff lam.1))).toAlgebra
  intro sFinite weightsFinite hTest q₀ hqPrime hq cq w _ hawaySupport finiteTest
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  intro μaway _ μbase _ μext _ haway hbase hext μreal _ χ m fInf _ _ realTest hvalues
    μH Index representative I M htransport Γ _ character term hasseKernelCard
  have hjReflex : 0 < jReflex := by
    change 0 < countReflexExponent θ C.distinguishedEmbedding C.hodgeFunction j
    rw [countReflexExponent_eq C hrank hunr θ j]
    exact hj
  obtain ⟨hmodels, hextRight⟩ := hlocal p hunr c θ j hj T
  let : μext.IsMulRightInvariant := hextRight μext hext
  obtain ⟨hprod, hbaseRight⟩ := splitAmbientHaar D C hD p Kfinite hsplit
    μreal μbase μaway hbase haway
  let : μbase.IsMulRightInvariant := hbaseRight
  have hfinite : finiteTest =
      fun x => complexHeckeFunction B.fj (localSplit p σ x).1 * hTest (localSplit p σ x).2 := by
    funext x
    rw [mul_comm]
    exact heckeConvolution_awayHeckeLabel σ p Kfinite (inverseOpposite U) hsplit ι s
      ((algebraMap Kcoeff (FiniteCompletion Kcoeff lam.1)) ∘ weights) B.fj x
  have hsupport : HasRegularFiniteSupportAt D q₀ cq w finiteTest := by
    rw [hfinite]
    simpa only [mul_comm] using
      (hasRegularFiniteSupportAt_split D hq cq w hTest (complexHeckeFunction B.fj) hawaySupport)
  obtain ⟨⟨r⟩, hregroup⟩ :=
    hgeometric hD p V.obj μreal μH realTest finiteTest Γ q₀ cq w hprod hsupport
  obtain ⟨_, hdata⟩ := hregroup M
  obtain ⟨⟨d⟩, hd⟩ := hdata r
  obtain ⟨hrational, hfiniteGeom, hΓ⟩ := hd d
  have htransport' (t : Index) :
      ∃ e : RegularCentralizerTransport D (M (regularTripleFibreMap T t).1).reference
          (representative t).rational,
        (M (regularTripleFibreMap T t).1).finite.atP.map (e.pointsContinuousEquiv (BaseField p)) =
          (I t).finite.atP ∧
        (M (regularTripleFibreMap T t).1).finite.away.map
          (e.pointsContinuousEquiv (PrimeToFiniteAdeles p)) = (I t).finite.away := by
    obtain ⟨a, ha, he⟩ := htransport t
    have hclass : a = (regularTripleFibreMap T t).1 := by
      calc
        a = regularRationalClass a.representative.val a.representative.property :=
          (Quotient.out_eq a).symm
        _ = (regularTripleFibreMap T t).1 := regularRationalClass_eq_iff.mpr ha
    let P (b : RegularRationalStableClass D) : Prop :=
      ∃ e : RegularCentralizerTransport D (M b).reference (representative t).rational,
        (M b).finite.atP.map (e.pointsContinuousEquiv (BaseField p)) = (I t).finite.atP ∧
        (M b).finite.away.map (e.pointsContinuousEquiv (PrimeToFiniteAdeles p)) = (I t).finite.away
    exact Eq.mp (congrArg P hclass) he
  have hcontinuous : Continuous realTest := by
    change Continuous (fun x => (m : ℂ)⁻¹ * ∑ i, (fInf i).toFun x)
    exact continuous_const.mul
      (continuous_finsetSum _ (fun i _ => continuous_of_isSmoothReal σ (fInf i).smooth))
  let g (φ : Gf → ℂ) (i : Σ a : RegularRationalStableClass D, RegularAdelicClass D a) :=
    (relativeHasseMultiplicity D (M i.1).reference : ℂ) *
      (d i).measures.term (orbitTest σ realTest φ (r i).val)
  let splitTest (x : Gf) := complexHeckeFunction B.fj (localSplit p σ x).1 * hTest (localSplit p σ x).2
  have hg : Function.HasFiniteSupport (g splitTest) :=
    congrArg (fun φ => Function.HasFiniteSupport (g φ)) hfinite ▸ hfiniteGeom
  have hΓ' : Γ.value = ∑ᶠ i, g splitTest i :=
    hΓ.trans (congrArg (fun φ => ∑ᶠ i, g φ i) hfinite)
  obtain ⟨hs, heq⟩ := regularFibreSumsComparison C ρ T B hD hunr hjReflex hmatch hsign
    hEll hmodels hmul μreal μbase μaway μext hbase hext hprod.isMulRightInvariant M I htransport'
    r d hrational realTest hcontinuous hvalues hTest hg
  exact ⟨hs, congrArg (fun z : ℂ => hasseKernelCard * z) (heq.trans hΓ'.symm)⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
