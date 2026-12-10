import Langlands.Analysis.WeightedFibreFinsum
import Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRealEllipticity
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularEllipticFibreComparison
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricTermDecomposition

/-! # Regrouping regular count and geometric terms -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzDual
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

open private isRegularRational_of_stableConj from
  Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleFibres

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace localPointsMeasurableSpace
  localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime]
  {D : CentralSimpleUnitaryData E K A n}
  {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j) (B : SphericalBaseChange hΦ T)

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (AlgebraicClosure (FiniteCompletion ℚ v)) :=
  AlgebraicClosure.instAlgebra (FiniteCompletion ℚ v)

local notation "σ" => D.rationalInvolution
local notation "Fp" => BaseField p
local notation "G₁" => KottwitzReal.normOne σ
local notation "Gℝ" => (σ).Points ℝ
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gp" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)
local notation "Gaway" => (σ).PrimeToPoints p
local notation "diag" x:max => ((σ).diagonalPoints Fp x : Gp)
local notation "γr" x:max => (σ).diagonalPoints ℝ x
local notation "γaway" x:max => (localSplit p σ ((σ).finiteAdelicDiagonal x)).2
local notation "τ" x:max => (σ).similitudeCentralizerInvolution x
local notation "χ" x:max => LinearMap.trace ℂ (ℂ ⊗[L] W)
  (D.coefficientRepresentation ρ (γr x))
local notation "Index" => frobeniusRegularEllipticClasses T
local notation "AdelicIndex" => Σ a : RegularRationalStableClass D, RegularAdelicClass D a
local notation "triple" t:max => (t).val.out.val
local notation "pEntry" t:max => (triple t).delta

/-- The ordinary and twisted centralizers in the matching loci have models
that are étale inner forms of a single quasi-split group. -/
abbrev RegularFibreInnerFormModels (γ : Gp) : Prop :=
  letI := T.extension.localData.topology
  letI := T.extension.localData.valuativeRel
  letI := T.extension.localData.localField
  letI := T.extensionAlgebra
  letI := T.extensionScalarTower
  let X : Set Gp := {y | IsStablyConjugate γ y}
  let Y : Set T.ExtensionPoints := {δ | T.IsNormOf γ δ}
  ∃ (q : QuasiSplitCentralizer p)
    (IF : ∀ y : X, CentralizerModel (p := p) (AlgHom.id Fp Fp) (y : Gp))
    (IU : ∀ δ : Y, CentralizerModel (p := p) T.extensionFrobenius (δ : T.ExtensionPoints)),
    (∀ y, q.action.IsEtaleInnerForm (IF y).group) ∧
    (∀ δ, q.action.IsEtaleInnerForm (IU δ).group)

private theorem regroupFinsum {S J : Type*} (π : J → S) (g : J → ℂ)
    (hg : Function.HasFiniteSupport g) :
    Function.HasFiniteSupport (fun s => ∑ᶠ i : {i : J // π i = s}, g i.val) ∧
      (∑ᶠ i, g i) = ∑ᶠ s, ∑ᶠ i : {i : J // π i = s}, g i.val := by
  classical
  change (Function.support g).Finite at hg
  have h (s : S) : (∑ᶠ i : {i : J // π i = s}, g i.val) =
      ∑ i ∈ hg.toFinset with π i = s, g i := by
    rw [← Finset.sum_subtype_eq_sum_filter]
    apply finsum_eq_sum_of_support_subset
    intro i hi
    simpa only [Finset.mem_coe, Finset.mem_subtype, hg.mem_toFinset, Function.mem_support] using hi
  refine ⟨?_, ?_⟩
  · apply (hg.image π).subset
    intro s hs
    rw [Function.mem_support, h] at hs
    obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hi
    exact ⟨i, hg.mem_toFinset.mp hm, he⟩
  · rw [finsum_eq_sum _ hg, finsum_congr h]
    exact (finsum_sum_filter π hg.toFinset g).symm

local notation "πG" => fun i : AdelicIndex => (i.1, regularAdelicAwayClass D p i.1 i.2)
local notation "πT" => regularTripleFibreMap T
local notation "Key" => RegularRationalStableClass D × ConjClasses Gaway
local notation "AdelicFibre" a:max x:max => {b : RegularAdelicClass D a //
  regularAdelicAwayClass D p a b = ConjClasses.mk x}

private def adelicFibreEquiv (a : RegularRationalStableClass D) (x : Gaway) :
    AdelicFibre a x ≃ {i : AdelicIndex // πG i = (a, ConjClasses.mk x)} where
  toFun b := ⟨⟨a, b.val⟩, congrArg (Prod.mk a) b.property⟩
  invFun := fun ⟨⟨a', b⟩, hb⟩ => by
    have h : a' = a := congrArg Prod.fst hb
    subst a'
    exact ⟨b, congrArg Prod.snd hb⟩
  left_inv b := by rfl
  right_inv := fun ⟨⟨a', b⟩, hb⟩ => by
    have h : a' = a := congrArg Prod.fst hb
    subst a'
    rfl

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] [Fact p.Prime] in
private theorem matchingAway_of_conj {F F' : Type} [Field F] [Algebra ℚ F] [Field F'] [Algebra ℚ F']
    {t : KottwitzTriple D p F} {u : KottwitzTriple D p F'}
    (h : t.HasMatchingAwayComponents)
    (hr : (σ).IsGeometricallyConjugate u.rational t.rational) (ha : IsConj t.away u.away) :
    u.HasMatchingAwayComponents := by
  intro v
  let ev := ((σ).pointsMap (IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ v.1)
    (AlgebraicClosure (FiniteCompletion ℚ v.1)))).comp (DefiniteForms.primeToLocalMap σ p v)
  exact (IsGeometricallyConjugate.overField hr).trans ((h v).trans (ev.map_isConj ha))

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem realStable_of_geometricallyConj {γ ζ : (σ).similitudes}
    (h : (σ).IsGeometricallyConjugate γ ζ) : KottwitzReal.IsStablyConjugate D (γr γ) (γr ζ) := by
  change IsConj ((σ).pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) _)
    ((σ).pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) _)
  simpa only [pointsMap_diagonalPoints] using (IsGeometricallyConjugate.overField (L := ℂ) h)

set_option maxHeartbeats 2300000 in
/-- The finite geometric sum over rational lifts equals the count sum, which
has finite support. The comparison uses the spectral criterion for real
ellipticity, common local inner-form models and the constancy of the relative
Hasse multiplicity in a rational stable class. -/
abbrev RegularFibreSumsComparisonStatement : Prop :=
  D.IsDivision → IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
  RegularStableOrbitalMatchingIdentity B → CommutativeCentralizerSignStatement.{0, 0, 0, 0} →
  (∀ γ, IsRegularRational D γ →
    (IsElliptic D γ ↔ KottwitzReal.IsElliptic D C (γr γ))) →
  (∀ γ, IsRegularRational D γ → RegularFibreInnerFormModels T (diag γ)) →
  (∀ γ ζ, IsRegularRational D γ → (σ).IsGeometricallyConjugate γ ζ →
    relativeHasseMultiplicity D ζ = relativeHasseMultiplicity D γ) →
  letI := T.extension.localData.topology
  letI := T.extension.localData.valuativeRel
  letI := T.extension.localData.localField
  letI := T.extensionAlgebra
  letI := T.extensionScalarTower
  ∀ (m₁ : Measure G₁) (mp : Measure Gp) (maway : Measure Gaway) (mU : Measure T.ExtensionPoints)
    [m₁.IsHaarMeasure] [mp.IsHaarMeasure] [maway.IsHaarMeasure] [mU.IsHaarMeasure]
    [mp.IsMulRightInvariant] [mU.IsMulRightInvariant],
  mp (c.level : Set Gp) = 1 → mU (T.extensionSubgroup : Set T.ExtensionPoints) = 1 →
  let m := realFiniteAmbientMeasure m₁ (splitFiniteAmbientMeasure p mp maway)
  m.IsMulRightInvariant →
  ∀ (M : ∀ a : RegularRationalStableClass D, RegularStableCentralizerMeasures D a p)
    (I : ∀ t : Index, RegularTripleOrbitalData T (triple t) maway mU),
  (∀ t, ∃ e : RegularCentralizerTransport D (M (πT t).1).reference (triple t).rational,
    (M (πT t).1).finite.atP.map (e.pointsContinuousEquiv Fp) = (I t).finite.atP ∧
    (M (πT t).1).finite.away.map (e.pointsContinuousEquiv (PrimeToFiniteAdeles p)) = (I t).finite.away) →
  ∀ (r : ∀ i : AdelicIndex, RegularAdelicLift D i.1 i.2)
    (d : ∀ i : AdelicIndex, RegularGeometricOrbitalData D (M i.1) m (r i).val),
  (∀ i, (d i).measures.rational Set.univ = (M i.1).rational Set.univ) →
  ∀ (f : Gℝ → ℂ), Continuous f → KottwitzReal.HasRegularStableOrbitalValues D C ρ m₁ f →
  ∀ (fa : Gaway → ℂ),
    let g (i : AdelicIndex) := (relativeHasseMultiplicity D (M i.1).reference : ℂ) *
      (d i).measures.term (orbitTest σ f
        (fun y => complexHeckeFunction B.fj (localSplit p σ y).1 * fa (localSplit p σ y).2) (r i).val)
    let s (t : Index) := (I t).term fa (fun γ => χ γ)
    Function.HasFiniteSupport g → Function.HasFiniteSupport s ∧ (∑ᶠ t, s t) = ∑ᶠ i, g i

set_option maxHeartbeats 3800000 in
theorem regularFibreSumsComparison : RegularFibreSumsComparisonStatement C ρ T B := by
  classical
  intro hD hunr hj hmatch hsign hEll hmodels hmul
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let := T.extensionAlgebra
  let := T.extensionScalarTower
  intro m₁ mp maway mU hm₁ _ _ _ _ _ hpone hUone m hm M I htransport r d hr f hf hvalues fa g s hg
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology Gf := points_secondCountableTopology σ (FiniteAdeles ℚ)
  let β (t : Index) := (twistedOrbitalIntegral T.twist (pEntry t)
    ((I t).atP.quotient ⟨pEntry t, Set.mem_singleton _⟩) (complexHeckeFunction T.phi)).re
  have hβ (t : Index) : 0 ≤ β t :=
    (twistedDoubleCosetNonnegative T.extensionLevel T.representative T.twist (pEntry t)
      ((I t).atP.quotient ⟨pEntry t, Set.mem_singleton _⟩)).1
  have hgroup (k : Key) :
      ∃ w : ℂ, Finite {t : Index // πT t = k} ∧
      (∀ t : {t : Index // πT t = k}, s t.val = w * (β t.val : ℂ)) ∧
      (∑ᶠ i : {i : AdelicIndex // πG i = k}, g i.val) =
        w * Complex.ofReal (∑ᶠ t : {t : Index // πT t = k}, β t.val) := by
    obtain ⟨a, ax⟩ := k
    refine Quotient.inductionOn ax ?_
    intro x
    let AF := AdelicFibre a x
    let TF := {t : Index // πT t = (a, ConjClasses.mk x)}
    let GF := {i : AdelicIndex // πG i = (a, ConjClasses.mk x)}
    change ∃ w : ℂ, Finite TF ∧ (∀ t : TF, s t.val = w * (β t.val : ℂ)) ∧
      (∑ᶠ i : GF, g i.val) = w * Complex.ofReal (∑ᶠ t : TF, β t.val)
    let e := adelicFibreEquiv (D := D) (p := p) a x
    have hAdelic : (∑ᶠ i : GF, g i.val) = ∑ᶠ i : AF, g ⟨a, i.val⟩ :=
      (finsum_comp_equiv (f := fun i : GF => g i.val) e).symm
    rw [hAdelic]
    let t₀ : KottwitzTriple D p ℚ := ⟨a.representative.val, x, 1⟩
    have ht (t : TF) : (σ).IsGeometricallyConjugate t.val.val.out.val.rational a.representative.val ∧
        IsConj t.val.val.out.val.away x :=
      (regularTripleFibreMap_eq_iff T t.val (hγ := a.representative.property)).mp
        (t.property.trans (congrArg (fun y => (y, ConjClasses.mk x)) (Quotient.out_eq a).symm))
    by_cases hAway : t₀.HasMatchingAwayComponents
    · have hreg := (rationalRegularityInCharts D a.representative.val a.representative.property).1 C
      have hR : IsRegularRational D (M a).reference :=
        isRegularRational_of_stableConj hD a.representative.property (M a).sameClass
      let γ := γr a.representative.val
      by_cases hell : KottwitzReal.IsElliptic D C γ
      · have hellR := (KottwitzReal.isElliptic_iff_of_isStablyConjugate D C
          (realStable_of_geometricallyConj (M a).sameClass)).mp hell
        have hEa := (hEll _ hR).mpr hellR
        let Q := (M a).finiteQuotient hEa
        let : CompactSpace (KottwitzReal.sliceCentralizer D (γr (M a).reference)) :=
          isCompact_iff_compactSpace.mp (KottwitzReal.isCompact_sliceCentralizer_of_isRegularElliptic
            D C ((rationalRegularityInCharts D _ hR).1 C) hellR)
        let eReal := (centralizerSliceEquiv σ (M a).reference).toHomeomorph.symm
        let : CompactSpace (τ (M a).reference).realSlice :=
          eReal.surjective.compactSpace eReal.continuous
        obtain ⟨rReal⟩ := KottwitzReal.harrisKottwitzStableClassMeasures D C m₁ hm₁ γ
          (KottwitzReal.IsRegularSemisimple.isSemisimple D C hreg)
        obtain ⟨q, IF, IU, innerF, innerU⟩ := hmodels _ hR
        have hmult (t : TF) : relativeHasseMultiplicity D (triple t.val).rational =
            relativeHasseMultiplicity D (M a).reference :=
          hmul _ _ hR ((M a).sameClass.symm.trans (ht t).1.symm)
        have htrans (t : TF) :
            ∃ et : RegularCentralizerTransport D (M a).reference (triple t.val).rational,
              (M a).finite.atP.map (et.pointsContinuousEquiv Fp) = (I t.val).finite.atP ∧
              (M a).finite.away.map (et.pointsContinuousEquiv (PrimeToFiniteAdeles p)) =
                (I t.val).finite.away := by
          let P (a' : RegularRationalStableClass D) : Prop :=
            ∃ et : RegularCentralizerTransport D (M a').reference (triple t.val).rational,
              (M a').finite.atP.map (et.pointsContinuousEquiv Fp) = (I t.val).finite.atP ∧
              (M a').finite.away.map (et.pointsContinuousEquiv (PrimeToFiniteAdeles p)) =
                (I t.val).finite.away
          exact (congrArg P (congrArg Prod.fst t.property)).mp (htransport t.val)
        obtain ⟨w, hfinite, hterm, htotal⟩ := regularEllipticFibreComparison C ρ T B (M a)
          hD hR hEa hunr hj hmatch hsign Q x hAway q IF IU innerF innerU m₁ mp maway mU
          hpone hUone hm I hmult htrans (fun i => r ⟨a, i.val⟩) (fun i => d ⟨a, i.val⟩)
          (fun i => hr ⟨a, i.val⟩) f hreg hell hf (hvalues _ hreg) rReal fa
        exact ⟨w, hfinite, fun t => (hterm t).2, htotal⟩
      · let : IsEmpty TF := ⟨fun t => hell <|
          (KottwitzReal.isElliptic_iff_of_isStablyConjugate D C (realStable_of_geometricallyConj
            (ht t).1)).mp ((hEll _ t.val.property).mp t.val.val.out.property.1)⟩
        refine ⟨0, inferInstance, isEmptyElim, ?_⟩
        rw [zero_mul]
        apply finsum_eq_zero_of_forall_eq_zero
        intro b
        let ζ := (r ⟨a, b.val⟩).val
        have hstable := (r ⟨a, b.val⟩).property.1
        have hregζ := (rationalRegularityInCharts D ζ
          (isRegularRational_of_stableConj hD a.representative.property hstable)).1 C
        have hne := mt (KottwitzReal.isElliptic_iff_of_isStablyConjugate D C
          (realStable_of_geometricallyConj hstable)).mpr hell
        have hv := regularGeometricTermVanishing C (M a) m₁ mp maway hm (d ⟨a, b.val⟩) f
          (KottwitzReal.HasRegularStableOrbitalValues.nonEllipticVanishing D C ρ hvalues)
          hregζ hne (complexHeckeFunction B.fj) fa
        change (relativeHasseMultiplicity D (M a).reference : ℂ) * _ = 0
        rw [hv, mul_zero]
    · let : IsEmpty TF := ⟨fun t => hAway (matchingAway_of_conj t.val.val.out.property.2.1
        (ht t).1.symm (ht t).2)⟩
      let : IsEmpty AF := ⟨fun b => by
        let z := b.val.out
        have hz := ((hasStableLocalComponents_split D p _ _ _).mp z.property).2.2
        exact hAway (matchingAway_of_conj hz (IsConj.refl _)
          ((regularAdelicAwayClass_eq_iff D p a b.val x).mp b.property))⟩
      refine ⟨0, inferInstance, isEmptyElim, ?_⟩
      rw [zero_mul]
      exact finsum_eq_zero_of_forall_eq_zero (fun b => isEmptyElim b)
  choose w hfinite hweight hsame using hgroup
  obtain ⟨hgeo, hsum⟩ := regroupFinsum πG g hg
  have hfibre (k : Key) : Function.HasFiniteSupport (fun t : {t : Index // πT t = k} => β t.val) := by
    let := hfinite k
    exact Set.toFinite _
  have hweighted : Function.HasFiniteSupport (fun k =>
      w k * Complex.ofReal (∑ᶠ t : {t : Index // πT t = k}, β t.val)) := by
    simpa only [← hsame] using hgeo
  have hpoint : s = fun t => w (πT t) * (β t : ℂ) :=
    funext fun t => hweight (πT t) ⟨t, rfl⟩
  rw [hpoint]
  obtain ⟨hs, he⟩ := Langlands.Analysis.weightedFibreFinsum πT w β hβ hfibre hweighted
  refine ⟨hs, he.trans ?_⟩
  simpa only [← hsame] using hsum.symm

end Langlands.Shimura.KottwitzGlobal
