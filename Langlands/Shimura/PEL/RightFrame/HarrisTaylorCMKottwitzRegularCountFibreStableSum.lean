import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRationalRegularity
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleNormOrbitals
import Langlands.Shimura.Unitary.KottwitzRegularCentralizerSign
import Langlands.Shimura.Unitary.KottwitzRegularChartSemisimple

/-! # The stable orbital sum of a regular count fibre -/

noncomputable section

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.Global Langlands.TraceFormula
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace localPointsMeasurableSpace localPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime]
  {D : CentralSimpleUnitaryData E K A n}

variable {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j) (B : SphericalBaseChange hΦ T)

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local notation "σ" => D.rationalInvolution
local notation "G" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)

/-- Local matching for a regular count fibre uses the twisted orbital measures of
the triples. It requires the common tangent normalization, inner-form models
and removal of the regular signs. -/
abbrev RegularCountFibreStableSumStatement : Prop :=
  D.IsDivision → IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
  RegularStableOrbitalMatchingIdentity B → CommutativeCentralizerSignStatement.{0, 0, 0, 0} →
  ∀ (t₀ : KottwitzTriple D p T.extension.field.Carrier)
    (hγ : IsRegularRational D t₀.rational),
    IsElliptic D t₀.rational → t₀.HasMatchingAwayComponents →
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    letI := T.extensionAlgebra
    letI := T.extensionScalarTower
    let γp := (σ).diagonalPoints (BaseField p) t₀.rational
    let X : Set G := {y | IsStablyConjugate γp y}
    let Y : Set T.ExtensionPoints := {δ | T.IsNormOf γp δ}
    let Fibre := {t : frobeniusRegularEllipticClasses T // regularTripleFibreMap T t =
      (regularRationalClass t₀.rational hγ, ConjClasses.mk t₀.away)}
    let δ (t : Fibre) : T.ExtensionPoints := t.val.val.out.val.delta
    let s (t : Fibre) : ({δ t} : Set T.ExtensionPoints) := ⟨δ t, Set.mem_singleton _⟩
    ∀ (rF : ConjugacyRepresentatives (MonoidHom.id G) X)
      (μaway : Measure ((σ).PrimeToPoints p))
      (μbase : Measure G) [μbase.IsHaarMeasure] [μbase.IsMulRightInvariant]
      (μext : Measure T.ExtensionPoints) [μext.IsHaarMeasure] [μext.IsMulRightInvariant],
      μbase (c.level : Set G) = 1 → μext (T.extensionSubgroup : Set T.ExtensionPoints) = 1 →
      ∀ (oF : RegularOrbitalMeasures (MonoidHom.id G) μbase X)
        (I : ∀ t : Fibre, RegularTripleOrbitalData T t.val.val.out.val μaway μext)
        (V : CentralizerTangentVolume γp) (Q : QuasiSplitCentralizer p)
        (IF : ∀ x : X, CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) (x : G))
        (IU : ∀ y : Y, CentralizerModel (p := p) T.extensionFrobenius (y : T.ExtensionPoints)),
        (∀ x, Q.action.IsEtaleInnerForm (IF x).group) →
        (∀ y, Q.action.IsEtaleInnerForm (IU y).group) →
        (∀ i, V.AssociatedOrdinaryHaar (rF.rep i : G) (oF.centralizer (rF.rep i))) →
        (∀ t, V.AssociatedTwistedHaar T (δ t) ((I t).atP.centralizer (s t))) →
        (∑ i, twistedOrbitalIntegral (MonoidHom.id G) (rF.rep i : G) (oF.quotient (rF.rep i))
          (complexHeckeFunction B.fj)) =
        ∑ᶠ t : Fibre, twistedOrbitalIntegral T.twist (δ t)
          ((I t).atP.quotient (s t)) (complexHeckeFunction T.phi)

set_option maxHeartbeats 1200000 in
theorem regularCountFibreStableSum : RegularCountFibreStableSumStatement T B := by
  classical
  intro hD hunr hj hmatch hsign t₀ hγ hEll hAway
  dsimp only
  intro rF μaway μbase hmF hmFr μext hmU hmUr hFone hUone oF I V Q IF IU innerF innerU hVF hVI
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let := T.extensionAlgebra
  let := T.extensionScalarTower
  let γp : G := (σ).diagonalPoints (BaseField p) t₀.rational
  let Y : Set T.ExtensionPoints := {δ | T.IsNormOf γp δ}
  have hreg : IsRegularSemisimple T.geometric γp :=
    (rationalRegularityInCharts D t₀.rational hγ).2 p T.geometric
  have hss := regularChartSemisimple (Φ := Φ) T.geometric hΦ γp hreg
  obtain ⟨_, ⟨rU⟩, hlocal⟩ := hmatch hunr hj γp hreg hss
  obtain ⟨e, hn, hcovers, hdistinct, oU, hoC, hoQ⟩ :=
    regularTripleNormOrbitals T hD t₀ hγ hEll hAway rU μaway μext I
  let r' : ConjugacyRepresentatives T.twist Y :=
    ⟨rU.count, fun i => ⟨(e i).val.val.out.val.delta, hn (e i)⟩, hcovers, hdistinct⟩
  have hVU (i : Fin r'.count) :
      V.AssociatedTwistedHaar T (r'.rep i : T.ExtensionPoints) (oU.centralizer (r'.rep i)) := by
    rw [hoC i]
    exact hVI (e i)
  have hstable := hlocal rF r' μbase μext hmF hmU hmFr hmUr hFone hUone oF oU V Q
    (fun i => IF (rF.rep i)) (fun i => IU (r'.rep i))
    (fun i => innerF (rF.rep i)) (fun i => innerU (r'.rep i)) hVF hVU
  have hs := hsign.2.1 B γp hreg rF r' μbase μext oF oU Q
    (fun i => IF (rF.rep i)) (fun i => IU (r'.rep i))
    (fun i => innerF (rF.rep i)) (fun i => innerU (r'.rep i))
  have heq := (hs.1.symm.trans hstable.2.2.1).trans hs.2
  simp only [ConjugacyRepresentatives.signedOrbitalIntegral, one_mul] at heq
  rw [heq, ← finsum_eq_sum_of_fintype, ← finsum_comp_equiv e]
  apply finsum_congr
  intro i
  rw [hoQ i]

end Langlands.Shimura.PEL.KottwitzPointCount
