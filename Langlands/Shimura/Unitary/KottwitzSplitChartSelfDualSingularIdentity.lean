import Langlands.Shimura.Unitary.KottwitzSplitCentralizerHaarComparison
import Langlands.Shimura.Unitary.KottwitzSplitChartSingularParts
import Langlands.Shimura.Unitary.KottwitzSplitChartSemisimpleCoordinates
import Langlands.Automorphic.AssociatedAdditiveInputs

/-! # The singular orbital identity at the split charts for self-dual centralizer measures -/

noncomputable section

open NumberField MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section At

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

local instance padicFieldCharZeroS (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- The canonical topology of the completion `K_w` as a `p`-adic field. -/
local instance splitPlaceFieldTopologyS (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    TopologicalSpace (splitPlaceField w).Carrier :=
  (splitPlaceField w).canonicalTopologicalData.topology

/-- `ℚ_p` acts on the canonical copy of `K_w` through the completion map. -/
local instance splitPlaceFieldAlgebraS (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Algebra (BaseField p) (splitPlaceField w).Carrier :=
  (FiniteExtension.completionMap (rationalPrimePlace p) w.1).toAlgebra

attribute [local instance] factorAlgebra factorTopology

/-- The centralizer measures `mx` on the centralizer of `x` and `md` on the twisted centralizer
of `δ` are one multiple `l` of the unit Haar measures (`unitHaarOfAdditive`) of the self-dual
measures, for the character `ψ` of `ℚ_p`, of the trace forms on the centralizer algebra `C_x`
(`chartCentralizerTraceForm`) and on the twisted centralizer algebra `C'_δ`
(`twistedChartCentralizerTraceForm`). The algebras and their unit groups carry their Borel
σ-algebras. -/
def SelfDualCentralizerMeasures (h : IsSplitAbovePrime E K p)
    (ψ : UnitaryAdditiveCharacter (BaseField p)) {x : LocalPoints σ (rationalPrimePlace p)}
    {delta : D.ExtensionPoints} (mx : Measure (twistedCentralizer (MonoidHom.id _) x))
    (md : letI := D.extension.localData.topology
      Measure (twistedCentralizer D.twist delta)) : Prop :=
  letI := D.extension.localData.topology
  letI : MeasurableSpace (chartCentralizerAlgebra c h x) := borel _
  letI : MeasurableSpace (chartCentralizerAlgebra c h x)ˣ := borel _
  letI : MeasurableSpace (twistedChartCentralizerAlgebra D h delta) := borel _
  letI : MeasurableSpace (twistedChartCentralizerAlgebra D h delta)ˣ := borel _
  ∃ l : ENNReal,
    mx.map (chartCentralizerEquiv c h x) =
      l • unitHaarOfAdditive (chartCentralizerAlgebra c h x)
        (pairingSelfDualMeasure ψ (chartCentralizerTraceForm c h x)) ∧
    md.map (twistedChartCentralizerEquiv D h delta) =
      l • unitHaarOfAdditive (twistedChartCentralizerAlgebra D h delta)
        (pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h delta))

/-- The orbital identity at `gamma` for centralizer Haar measures that are one multiple `l` of
the unit Haar measures of the self-dual measures (for a character `ψ` of `ℚ_p`) of the trace
forms on the centralizer algebra `C_x` (`chartCentralizerTraceForm`) and on the twisted
centralizer algebra `C'_δ` (`twistedChartCentralizerTraceForm`). The other hypotheses and the
conclusion are those of `SingularOrbitalIdentityAt`. -/
def SelfDualSingularOrbitalIdentityAt (h : IsSplitAbovePrime E K p)
    (B : SphericalBaseChange hΦ D) (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  letI := D.extension.localData.topology
  letI := D.extension.localData.valuativeRel
  letI := D.extension.localData.localField
  letI := D.extensionAlgebra
  letI := D.extensionScalarTower
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let f := complexHeckeFunction B.fj
  let phi := complexHeckeFunction D.phi
  ∀ (x : G) (delta : D.ExtensionPoints), IsStablyConjugate gamma x → D.IsNormOf gamma delta →
    ∀ (mF : Measure G) (mU : Measure D.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1 →
      ∀ (ψ : UnitaryAdditiveCharacter (BaseField p))
        (mx : Measure (twistedCentralizer idG x)) [mx.IsHaarMeasure] [mx.IsMulRightInvariant]
        (md : Measure (twistedCentralizer D.twist delta)) [md.IsHaarMeasure]
        [md.IsMulRightInvariant]
        (nx : Measure (LeftQuotient (twistedCentralizer idG x)))
        (nd : Measure (LeftQuotient (twistedCentralizer D.twist delta))),
        IsCompatible (twistedCentralizer idG x) mF mx nx →
        IsCompatible (twistedCentralizer D.twist delta) mU md nd →
        SelfDualCentralizerMeasures h ψ mx md →
        Integrable (twistedOrbitFunction idG x f) nx →
        Integrable (twistedOrbitFunction D.twist delta phi) nd →
        ∀ (IF : CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) x)
          (IU : CentralizerModel (p := p) D.extensionFrobenius delta),
          twistedOrbitalIntegral idG x nx f =
            (-1 : ℂ) ^ (((GroupScheme.splitRank IF.group).toNat : ℤ) -
              (GroupScheme.splitRank IU.group).toNat) *
              twistedOrbitalIntegral D.twist delta nd phi

/-- The standard additive character of `ℚ_p`: the restriction of the standard character of the
adeles of `ℚ`. -/
def baseFieldCharacter (p : ℕ) [Fact p.Prime] : UnitaryAdditiveCharacter (BaseField p) where
  toAddChar := HeckeFunctionalEquation.finiteAdditiveRestriction
    (HeckeFunctionalEquation.standardGlobalAdditiveCharacter ℚ) (rationalPrimePlace p)
  continuous_toFun := HeckeFunctionalEquation.continuous_finiteAdditiveRestriction _ _
  nontrivial :=
    HeckeFunctionalEquation.finiteAdditiveRestriction_standardGlobalAdditiveCharacter_ne_one ℚ _

/-- **The tangent-volume identity from the self-dual identity.** At a semisimple `gamma` of a
split chart, `SelfDualSingularOrbitalIdentityAt` implies `SingularOrbitalIdentityAt`: centralizer
measures normalized by one tangent volume are one multiple of the self-dual unit measures
(`exists_map_centralizerEquivs_eq_smul_selfDual`), whose trace form on `C_x` is nondegenerate
(`chartCentralizerTraceForm_nondegenerate`). -/
theorem singularOrbitalIdentityAt_of_selfDual (h : IsSplitAbovePrime E K p)
    (B : SphericalBaseChange hΦ D) {gamma : LocalPoints σ (rationalPrimePlace p)}
    (hss : IsSemisimple D.geometric gamma) (H : SelfDualSingularOrbitalIdentityAt h B gamma) :
    SingularOrbitalIdentityAt B gamma := by
  intro x delta hx hdelta mF mU hmF hmU hrF hrU hlevF hlevU V mx _ _ md _ _ nx nd hcx hcd
    hassx hassd hintx hintd IF IU
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  let := D.extensionAlgebra
  have := D.extensionScalarTower
  let : MeasurableSpace (chartCentralizerAlgebra c h x) := borel _
  have : BorelSpace (chartCentralizerAlgebra c h x) := ⟨rfl⟩
  let : MeasurableSpace (chartCentralizerAlgebra c h x)ˣ := borel _
  have : BorelSpace (chartCentralizerAlgebra c h x)ˣ := ⟨rfl⟩
  let : MeasurableSpace (twistedChartCentralizerAlgebra D h delta) := borel _
  have : BorelSpace (twistedChartCentralizerAlgebra D h delta) := ⟨rfl⟩
  let : MeasurableSpace (twistedChartCentralizerAlgebra D h delta)ˣ := borel _
  have : BorelSpace (twistedChartCentralizerAlgebra D h delta)ˣ := ⟨rfl⟩
  have hnd := chartCentralizerTraceForm_nondegenerate c h x fun w =>
    isSemisimple_chart_of_isStablyConjugate D.geometric hss hx w.1
  obtain ⟨-, hl⟩ := exists_map_centralizerEquivs_eq_smul_selfDual D h V (baseFieldCharacter p)
    hnd hassx hassd
  exact H x delta hx hdelta mF mU hmF hmU hrF hrU hlevF hlevU (baseFieldCharacter p) mx md nx nd
    hcx hcd hl hintx hintd IF IU

end At

/-- **The singular orbital identity at the split charts for self-dual centralizer measures.**
The statement `SplitChartSingularOrbitalIdentityStatement` with the tangent-volume normalization
of the centralizer measures replaced by self-dual measures of the trace forms
(`SelfDualSingularOrbitalIdentityAt`). -/
def SplitChartSelfDualSingularOrbitalIdentityStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime]
    (h : IsSplitAbovePrime E K p)
    (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
    (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
    (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
    IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
    (∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
      StableOrbitalMatchingAt B gamma) →
    ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsSemisimple D.geometric gamma →
      SelfDualSingularOrbitalIdentityAt h B gamma

/-- The self-dual statement implies the singular orbital identity statement. -/
theorem splitChartSingularOrbitalIdentity_of_selfDual
    (H : SplitChartSelfDualSingularOrbitalIdentityStatement.{u, v, w, uU}) :
    SplitChartSingularOrbitalIdentityStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ Φ hΦ nfun j D B hK hj hreg
    gamma hss
  exact singularOrbitalIdentityAt_of_selfDual hsplit B hss
    (H E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj hreg gamma hss)

end Langlands.Shimura.KottwitzLocal
