import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRationalRegularity
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleFibres
import Langlands.Shimura.Unitary.KottwitzRegularChartSemisimple
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Local matching on a fibre of regular Kottwitz triples -/

noncomputable section

open MeasureTheory MeasureTheory.Measure NumberField
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzDual
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace localPointsMeasurableSpace localPointsBorelSpace

private theorem orbitalIntegral_eq_of_centralizer_map {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
    {twist : G →* G} (hc : Continuous twist) {δ δ' : G} (g : G)
    (h : twistedConj twist g δ = δ')
    {m : Measure (twistedCentralizer twist δ)} [m.IsMulRightInvariant]
    {m' : Measure (twistedCentralizer twist δ')} [m'.IsMulRightInvariant] [m'.IsHaarMeasure]
    {ν : Measure (LeftQuotient (twistedCentralizer twist δ))}
    {ν' : Measure (LeftQuotient (twistedCentralizer twist δ'))}
    (hν : IsCompatible (twistedCentralizer twist δ) μ m ν)
    (hν' : IsCompatible (twistedCentralizer twist δ') μ m' ν')
    (hm : m' = cast (congrArg (fun y => Measure (twistedCentralizer twist y)) h)
      (Measure.map (twistedCentralizerConj twist δ g) m)) (f : G → ℂ) :
    twistedOrbitalIntegral twist δ' ν' f = twistedOrbitalIntegral twist δ ν f := by
  subst δ'
  have hmap := isCompatible_map_twistedConj twist δ g m m' μ hm ν hν
  have hclosed := isClosed_twistedCentralizer_of_continuous twist hc (twistedConj twist g δ)
  have heq := IsCompatible.unique hclosed hν' hmap
  rw [heq]
  exact (twistedOrbitalIntegral_map_conj twist δ g ν f).2

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n : ℕ}
  {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution

variable {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j) (B : SphericalBaseChange hΦ T)

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local notation "G" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)

/-- The ordinary stable sum at the rational entry equals the twisted count sum in
its rational stable and ordinary away fibre, for the matching tangent volume,
unit centralizer signs, and conjugation transport of the twisted centralizer Haar. -/
abbrev RegularCountLocalMatchingStatement : Prop :=
  D.IsDivision → IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
  RegularStableOrbitalMatchingIdentity B →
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
    ∀ (rF : ConjugacyRepresentatives (MonoidHom.id G) X)
      (rU : ConjugacyRepresentatives T.twist Y)
      (mF : Measure G) [mF.IsHaarMeasure] [mF.IsMulRightInvariant]
      (mU : Measure T.ExtensionPoints) [mU.IsHaarMeasure] [mU.IsMulRightInvariant],
      mF (c.level : Set G) = 1 → mU (T.extensionSubgroup : Set T.ExtensionPoints) = 1 →
      ∀ (oF : RegularOrbitalMeasures (MonoidHom.id G) mF X)
        (oU : RegularOrbitalMeasures T.twist mU Y)
        (counts : ∀ t : Fibre, RegularOrbitalMeasures T.twist mU {δ t})
        (V : CentralizerTangentVolume γp) (Q : QuasiSplitCentralizer p)
        (IF : ∀ i, CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) (rF.rep i : G))
        (IU : ∀ i, CentralizerModel (p := p) T.extensionFrobenius (rU.rep i : T.ExtensionPoints))
        (innerF : ∀ i, Q.action.IsEtaleInnerForm (IF i).group)
        (innerU : ∀ i, Q.action.IsEtaleInnerForm (IU i).group),
        (∀ i, V.AssociatedOrdinaryHaar (rF.rep i : G) (oF.centralizer (rF.rep i))) →
        (∀ i, V.AssociatedTwistedHaar T (rU.rep i : T.ExtensionPoints) (oU.centralizer (rU.rep i))) →
        (∀ i, centralizerSign Q (IF i).group (innerF i) = 1) →
        (∀ i, centralizerSign Q (IU i).group (innerU i) = 1) →
        (∀ (t : Fibre) (i : Fin rU.count),
          IsTwistedConjugate ⊤ T.twist (rU.rep i : T.ExtensionPoints) (δ t) →
          ∃ (g : T.ExtensionPoints) (hg : twistedConj T.twist g (rU.rep i : T.ExtensionPoints) = δ t),
            (counts t).centralizer ⟨δ t, Set.mem_singleton _⟩ =
              cast (congrArg (fun y => Measure (twistedCentralizer T.twist y)) hg)
                (Measure.map (twistedCentralizerConj T.twist (rU.rep i : T.ExtensionPoints) g)
                  (oU.centralizer (rU.rep i)))) →
        (∑ i, twistedOrbitalIntegral (MonoidHom.id G) (rF.rep i : G) (oF.quotient (rF.rep i))
          (complexHeckeFunction B.fj)) =
        ∑ᶠ t : Fibre, twistedOrbitalIntegral T.twist (δ t)
          ((counts t).quotient ⟨δ t, Set.mem_singleton _⟩) (complexHeckeFunction T.phi)

theorem regularCountLocalMatching : RegularCountLocalMatchingStatement T B := by
  classical
  intro hD hunr hj hmatch t₀ hγ hEll hAway
  dsimp only
  intro rF rU mF hmF hmFr mU hmU hmUr hFone hUone oF oU counts V Q IF IU innerF innerU
    hVF hVU hsignF hsignU htransport
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let := T.extensionAlgebra
  let := T.extensionScalarTower
  let γp : G := (σ).diagonalPoints (BaseField p) t₀.rational
  have hreg : IsRegularSemisimple T.geometric γp :=
    (rationalRegularityInCharts D t₀.rational hγ).2 p T.geometric
  have hss := regularChartSemisimple (Φ := Φ) T.geometric hΦ γp hreg
  have hstable := (hmatch hunr hj γp hreg hss).2.2 rF rU mF mU hmF hmU hmFr hmUr hFone hUone
    oF oU V Q IF IU innerF innerU hVF hVU
  have heq := hstable.2.2.1
  simp only [ConjugacyRepresentatives.signedOrbitalIntegral, hsignF, hsignU, one_mul] at heq
  rw [heq, ← finsum_eq_sum_of_fintype]
  obtain ⟨e, he⟩ := regularTripleFibreEquivalence T hD t₀ hγ hEll hAway rU
  rw [← finsum_comp_equiv e]
  apply finsum_congr
  intro t
  obtain ⟨g, hg, hmap⟩ := htransport t (e t) (he t)
  have := extension_isTopologicalRing T
  have := T.extension.localData.fieldT2
  have : LocallyCompactSpace T.extension.field.Carrier :=
    T.extension.localData.localField.toLocallyCompactSpace
  have := AlgebraInvolution.points_t2Space σ T.extension.field.Carrier
  have := AlgebraInvolution.points_locallyCompactSpace σ T.extension.field.Carrier
  let r := rU.rep (e t)
  let s : ({t.val.val.out.val.delta} : Set T.ExtensionPoints) := ⟨_, Set.mem_singleton _⟩
  let : (oU.centralizer r).IsMulRightInvariant := oU.rightInvariant r
  let : ((counts t).centralizer s).IsMulRightInvariant := (counts t).rightInvariant s
  let : ((counts t).centralizer s).IsHaarMeasure := (counts t).haar s
  exact (orbitalIntegral_eq_of_centralizer_map (continuous_twist T) g hg
    (oU.compatible r) ((counts t).compatible s) hmap (complexHeckeFunction T.phi)).symm

end Langlands.Shimura.PEL.KottwitzPointCount
