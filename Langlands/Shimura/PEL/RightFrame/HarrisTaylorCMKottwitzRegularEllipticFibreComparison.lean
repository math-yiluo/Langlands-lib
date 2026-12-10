import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountFibreStableSum
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularEllipticGeometricFibreNormalization
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularReferenceTangentVolume
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleReferenceWeight
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleTwistedTangent
import Langlands.Shimura.Unitary.KottwitzTwistedDoubleCosetNonnegative
import Mathlib.Basic.Complex.BigOperators

/-! # Comparison on a regular elliptic fibre -/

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

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace localPointsMeasurableSpace
  localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime]
  {D : CentralSimpleUnitaryData E K A n} {a : RegularRationalStableClass D}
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
local notation "AdelicFibre" x:max => {b : RegularAdelicClass D a //
  regularAdelicAwayClass D p a b = ConjClasses.mk x}
local notation "Index" => frobeniusRegularEllipticClasses T
local notation "CountFibre" x:max => {t : Index //
  regularTripleFibreMap T t = (a, ConjClasses.mk x)}
local notation "triple" t:max => (t).val.out.val
local notation "pEntry" t:max => (triple t).delta

set_option maxHeartbeats 2600000 in
/-- The elliptic geometric fibre total and the count terms have one common
weight. The remaining factors on the count side are the nonnegative real
parts of the twisted orbital integrals. -/
abbrev RegularEllipticFibreComparisonStatement
    (M : RegularStableCentralizerMeasures D a p) : Prop :=
  ∀ [SecondCountableTopology Gf] [CompactSpace (τ M.reference).realSlice],
    D.IsDivision → IsRegularRational D M.reference → IsElliptic D M.reference →
    IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
    RegularStableOrbitalMatchingIdentity B → CommutativeCentralizerSignStatement.{0, 0, 0, 0} →
    ∀ (_Q : FiniteCentralizerQuotient (τ M.reference) M.finite.product) (x : Gaway),
    (⟨a.representative.val, x, 1⟩ : KottwitzTriple D p ℚ).HasMatchingAwayComponents →
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    letI := T.extensionAlgebra
    letI := T.extensionScalarTower
    let X : Set Gp := {y | IsStablyConjugate (diag M.reference) y}
    let Y : Set T.ExtensionPoints := {δ | T.IsNormOf (diag M.reference) δ}
    ∀ (q : QuasiSplitCentralizer p)
      (IF : ∀ y : X, CentralizerModel (p := p) (AlgHom.id Fp Fp) (y : Gp))
      (IU : ∀ δ : Y, CentralizerModel (p := p) T.extensionFrobenius (δ : T.ExtensionPoints)),
    (∀ y, q.action.IsEtaleInnerForm (IF y).group) →
    (∀ δ, q.action.IsEtaleInnerForm (IU δ).group) →
    ∀ (m₁ : Measure G₁) (mp : Measure Gp) (maway : Measure Gaway) (mU : Measure T.ExtensionPoints)
      [m₁.IsHaarMeasure] [mp.IsHaarMeasure] [maway.IsHaarMeasure] [mU.IsHaarMeasure]
      [mp.IsMulRightInvariant] [mU.IsMulRightInvariant],
    mp (c.level : Set Gp) = 1 → mU (T.extensionSubgroup : Set T.ExtensionPoints) = 1 →
    let m := realFiniteAmbientMeasure m₁ (splitFiniteAmbientMeasure p mp maway)
    m.IsMulRightInvariant →
    ∀ (I : ∀ t : Index, RegularTripleOrbitalData T (triple t) maway mU),
    (∀ t : CountFibre x, relativeHasseMultiplicity D (triple t.val).rational =
      relativeHasseMultiplicity D M.reference) →
    (∀ t : CountFibre x, ∃ e : RegularCentralizerTransport D M.reference (triple t.val).rational,
      M.finite.atP.map (e.pointsContinuousEquiv Fp) = (I t.val).finite.atP ∧
      M.finite.away.map (e.pointsContinuousEquiv (PrimeToFiniteAdeles p)) = (I t.val).finite.away) →
    ∀ (r : ∀ b : AdelicFibre x, RegularAdelicLift D a b.val)
      (d : ∀ b : AdelicFibre x, RegularGeometricOrbitalData D M m (r b).val),
    (∀ b, (d b).measures.rational Set.univ = M.rational Set.univ) →
    let γ := γr a.representative.val
    ∀ (f : Gℝ → ℂ),
    KottwitzReal.IsRegularSemisimple D C γ → KottwitzReal.IsElliptic D C γ → Continuous f →
    KottwitzReal.HasStableOrbitalValuesAt D C ρ m₁ f γ →
    KottwitzReal.StableClassMeasures D C m₁ γ →
    ∀ (fa : Gaway → ℂ),
      let b (t : Index) := (twistedOrbitalIntegral T.twist (pEntry t)
        ((I t).atP.quotient ⟨pEntry t, Set.mem_singleton _⟩) (complexHeckeFunction T.phi)).re
      ∃ w : ℂ, Finite (CountFibre x) ∧
        (∀ t : CountFibre x, 0 ≤ b t.val ∧ (I t.val).term fa (fun z => χ z) = w * (b t.val : ℂ)) ∧
        (∑ᶠ u : AdelicFibre x, (relativeHasseMultiplicity D M.reference : ℂ) *
          (d u).measures.term (orbitTest σ f
            (fun y => complexHeckeFunction B.fj (localSplit p σ y).1 * fa (localSplit p σ y).2)
            (r u).val)) = w * Complex.ofReal (∑ᶠ t : CountFibre x, b t.val)

set_option maxHeartbeats 2600000 in
theorem regularEllipticFibreComparison (M : RegularStableCentralizerMeasures D a p) :
    RegularEllipticFibreComparisonStatement C ρ T B M := by
  classical
  intro _ _ hD hγ hEll hunr hj hmatch hsign Q x hAway X Y
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let := T.extensionAlgebra
  let := T.extensionScalarTower
  intro q IF IU innerF innerU m₁ mp maway mU _ _ _ _ _ _ hpone hUone m hm I hmult htransport
    r d hr γ f hregular hell hf hvalues rReal fa b
  let t₀ : KottwitzTriple D p T.extension.field.Carrier := ⟨M.reference, x, 1⟩
  have hAway₀ : t₀.HasMatchingAwayComponents := fun v =>
    (IsGeometricallyConjugate.overField M.sameClass.symm).trans (hAway v)
  have hkey : regularRationalClass M.reference hγ = a :=
    (regularRationalClass_eq_iff.mpr M.sameClass.symm).trans (Quotient.out_eq a)
  let F₀ := {t : Index // regularTripleFibreMap T t =
    (regularRationalClass M.reference hγ, ConjClasses.mk x)}
  let eF : CountFibre x ≃ F₀ :=
    Equiv.subtypeEquivRight fun t => by rw [hkey]
  have hreg := (rationalRegularityInCharts D M.reference hγ).2 p T.geometric
  have hss := regularChartSemisimple T.geometric hΦ (diag M.reference) hreg
  obtain ⟨⟨rF⟩, ⟨rU⟩, _⟩ := hmatch hunr hj _ hreg hss
  obtain ⟨R, hR⟩ := regularReferenceTangentVolume T.geometric M hγ
  obtain ⟨b₀, hμ, hμR, ν, hν, rp, op, hVp, hgeo⟩ :=
    regularEllipticGeometricFibreNormalization C ρ T.geometric M R hD hγ hR Q x hAway
      m₁ mp maway hm r d hr f hregular hell hf hvalues rReal rF
  let := hμ
  let := hμR
  let ζ := (r b₀).val
  have hζ : IsConj (γaway ζ) x := by
    have hl := (r b₀).property.2.2
    exact (((MonoidHom.snd Gp Gaway).comp (localSplit p σ).toMonoidHom).map_isConj hl).trans
      ((regularAdelicAwayClass_eq_iff D p a b₀.val x).mp b₀.property)
  have hclass (t : CountFibre x) :
      (σ).IsGeometricallyConjugate M.reference (triple t.val).rational ∧
        IsConj (triple t.val).away x := by
    have h := (regularTripleFibreMap_eq_iff T t.val (hγ := hγ)).mp (eF t).property
    exact ⟨h.1.symm, h.2⟩
  have hV (t : F₀) : R.volume.AssociatedTwistedHaar T (pEntry t.val)
      ((I t.val).atP.centralizer ⟨pEntry t.val, Set.mem_singleton _⟩) := by
    let u : CountFibre x := eF.symm t
    obtain ⟨e, he, _⟩ := htransport u
    exact regularTripleTwistedTangent M (I t.val) R hD hγ (hclass u).1 e hR he
  have hlocal := regularCountFibreStableSum T B hD hunr hj hmatch hsign
    t₀ hγ hEll hAway₀ rp maway mp mU hpone hUone op (fun t => I t.val) R.volume q IF IU
      innerF innerU hVp hV
  obtain ⟨e, _⟩ := regularTripleFibreEquivalence T hD t₀ hγ hEll hAway₀ rU
  let : Finite (CountFibre x) := Finite.of_equiv _ (eF.trans e).symm
  let := Fintype.ofFinite (CountFibre x)
  let z (t : Index) := twistedOrbitalIntegral T.twist (pEntry t)
    ((I t).atP.quotient ⟨pEntry t, Set.mem_singleton _⟩) (complexHeckeFunction T.phi)
  have hnonneg (t : Index) : 0 ≤ b t ∧ z t = Complex.ofReal (b t) :=
    twistedDoubleCosetNonnegative T.extensionLevel T.representative T.twist (pEntry t)
      ((I t).atP.quotient ⟨pEntry t, Set.mem_singleton _⟩)
  let w := (relativeHasseMultiplicity D M.reference : ℂ) * (Q.covolume : ℂ) *
    orbitalIntegral (γaway ζ) ν fa * χ M.reference
  refine ⟨w, inferInstance, ?_, ?_⟩
  · intro t
    obtain ⟨et, hp, ha⟩ := htransport t
    refine ⟨(hnonneg t.val).1, ?_⟩
    have he := regularTripleReferenceWeight ρ M (I t.val) ζ hD hγ (hclass t).1
      (hmult t) Q et (d b₀).transport hp ha ((hclass t).2.trans hζ.symm) ν hν fa
    change (I t.val).term fa (fun y => χ y) = w * z t.val at he
    rw [he, (hnonneg t.val).2]
  · have hreindex : (∑ᶠ t : F₀, z t.val) = ∑ᶠ t : CountFibre x, z t.val :=
      (finsum_comp_equiv (f := fun t : F₀ => z t.val) eF).symm
    have hzsum : (∑ᶠ t : CountFibre x, z t.val) = Complex.ofReal (∑ᶠ t : CountFibre x, b t.val) := by
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun t _ => (hnonneg t.val).2
    change (∑ i, orbitalIntegral (rp.rep i : Gp) (op.quotient (rp.rep i))
      (complexHeckeFunction B.fj)) = ∑ᶠ t : F₀, z t.val at hlocal
    rw [hgeo (complexHeckeFunction B.fj) fa, hlocal, hreindex, hzsum]

end Langlands.Shimura.KottwitzGlobal
