import Langlands.Shimura.Unitary.KottwitzRegularCentralizerSignProof
import Langlands.Shimura.Unitary.KottwitzRegularSphericalFundamentalLemma
import Langlands.Global.FiniteCompletionLocalField
import Langlands.GroupScheme.Rational.CompactPointsAnisotropy

/-! # Reduction of regular spherical matching to unsigned sums -/
noncomputable section

open NumberField MeasureTheory
open scoped BigOperators ENNReal TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

open _root_.CategoryTheory Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2000000
private local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

/-- The extension datum forces positive matrix size by compactness of the base level. -/
theorem UnramifiedExtensionDatum.rank_pos {l : ℕ}
    (X : UnramifiedExtensionDatum.{u,v,w,uU} c θ l) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    subst hn
    have hsub : Subsingleton (BaseField p ⊗[ℚ] A) := by
      refine ⟨fun a b => (chartEquiv c.charts).injective ?_⟩
      funext w
      ext k l
      exact k.elim0
    have hlev : (c.level : Set (LocalPoints σ (rationalPrimePlace p))) = Set.univ := by
      refine Set.eq_univ_of_forall fun g => (c.mem_level g).mpr ⟨?_, ?_⟩
      · rw [mem_integralMatrices]
        exact fun w k => k.elim0
      · rw [mem_integralMatrices]
        exact fun w k => k.elim0
    have hsurj : Function.Surjective
        (AlgebraInvolution.Points.multiplier σ.rationalInvolution (BaseField p)) := by
      intro l
      have hmem : ((1, l) : (BaseField p ⊗[ℚ] A)ˣ × (BaseField p)ˣ) ∈
          (σ.rationalInvolution.baseChange (BaseField p)).similitudes := by
        rw [AlgebraInvolution.mem_similitudes_iff]
        exact Subsingleton.elim _ _
      exact ⟨⟨(1, l), hmem⟩, rfl⟩
    have hc : IsCompact (Set.univ : Set (LocalPoints σ (rationalPrimePlace p))) := by
      rw [← hlev]
      exact X.baseCompact
    have hcU : IsCompact (Set.univ : Set (BaseField p)ˣ) := by
      have := hc.image
        (AlgebraInvolution.Points.continuous_multiplier σ.rationalInvolution (BaseField p))
      rwa [Set.image_univ, hsurj.range_eq] at this
    let : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
    let : IsNonarchimedeanLocalField (BaseField p) :=
      FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
    exact Langlands.GroupScheme.not_isCompact_univ_units (BaseField p) hcU
  · exact hn

/-- Matching in the given tangent normalizations with all weights one. -/
def UnramifiedExtensionDatum.UnsignedRegularMatching
    {E : Type u} {K : Type v} {A : Type w}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
    {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
    {l : ℕ}
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l)
    (f : LevelHecke.LevelHeckeAlgebra ℚ c.level)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup) : Prop :=
  letI := X.extension.localData.topology
  letI := X.extension.localData.valuativeRel
  letI := X.extension.localData.localField
  letI := X.extensionAlgebra
  haveI : IsScalarTower ℚ (BaseField p) X.extension.field.Carrier :=
    IsScalarTower.of_algebraMap_eq' X.extension.baseMap.comp_algebraMap.symm
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let fC := complexHeckeFunction f
  let phiC := complexHeckeFunction φ
  ∀ gamma : G, IsRegularSemisimple X.geometric gamma →
    let Xs : Set G := {x | IsStablyConjugate gamma x}
    let Ys : Set X.ExtensionPoints := {x | X.IsNormOf gamma x}
    Nonempty (ConjugacyRepresentatives idG Xs) ∧
    Nonempty (ConjugacyRepresentatives X.twist Ys) ∧
    ∀ (rF : ConjugacyRepresentatives idG Xs) (rU : ConjugacyRepresentatives X.twist Ys)
      (mF : Measure G) (mU : Measure X.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (X.extensionSubgroup : Set X.ExtensionPoints) = 1 →
      ∀ (oF : RegularOrbitalMeasures idG mF Xs) (oU : RegularOrbitalMeasures X.twist mU Ys)
        (V : CentralizerTangentVolume gamma),
        (∀ i, V.AssociatedOrdinaryHaar (rF.rep i : G) (oF.centralizer (rF.rep i))) →
        (∀ i, V.AssociatedExtensionHaar X (rU.rep i : X.ExtensionPoints)
          (oU.centralizer (rU.rep i))) →
        (∀ i, Integrable (twistedOrbitFunction idG (rF.rep i : G) fC)
          (oF.quotient (rF.rep i))) ∧
        (∀ i, Integrable (twistedOrbitFunction X.twist (rU.rep i : X.ExtensionPoints) phiC)
          (oU.quotient (rU.rep i))) ∧
        rF.signedOrbitalIntegral oF (fun _ => 1) fC = rU.signedOrbitalIntegral oU (fun _ => 1) phiC

theorem UnramifiedExtensionDatum.UnsignedRegularMatching.regular {l : ℕ}
    {X : UnramifiedExtensionDatum.{u,v,w,uU} c θ l}
    {f : LevelHecke.LevelHeckeAlgebra ℚ c.level}
    {φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup}
    (h : X.UnsignedRegularMatching f φ) : X.RegularStableMatching f φ := by
  let := X.extension.localData.topology
  let := X.extension.localData.valuativeRel
  let := X.extension.localData.localField
  let := X.extensionAlgebra
  let : IsScalarTower ℚ (BaseField p) X.extension.field.Carrier :=
    IsScalarTower.of_algebraMap_eq' X.extension.baseMap.comp_algebraMap.symm
  intro gamma hgamma
  obtain ⟨hF,hU,H⟩ := h gamma hgamma
  refine ⟨hF,hU,?_⟩
  intro rF rU mF mU hmF hmU hrF hrU hK hL oF oU V Q IF IU innerF innerU hvF hvU
  obtain ⟨hiF,hiU,heq⟩ := H rF rU mF mU hmF hmU hrF hrU hK hL oF oU V hvF hvU
  obtain ⟨i, _⟩ := rF.covers ⟨gamma, ⟨1, by simp⟩⟩
  let : IsCommMonObj (IF i).group.X :=
    (IF i).isCommMonObj_of_separable_chart (c := c) fun w => by
      rw [charpoly_chart_of_isStablyConjugate X.geometric (rF.rep i).property]
      exact separable_chart_of_isRegularSemisimple X.geometric hgamma w
  let : IsCommMonObj Q.group.X := Q.action.isCommMonObj_of_commutative_innerForm (innerF i)
  have hs := commutativeCentralizerSign.{u,v,w,uU}.1
  have hwF : (fun i => centralizerSign Q (IF i).group (innerF i)) = fun _ => 1 :=
    funext fun i => hs p Q (IF i).group (innerF i)
  have hwU : (fun i => centralizerSign Q (IU i).group (innerU i)) = fun _ => 1 :=
    funext fun i => hs p Q (IU i).group (innerU i)
  refine ⟨hiF,hiU,?_⟩
  rw [hwF, hwU]
  refine ⟨heq, fun hn => heq.trans ?_⟩
  exact Finset.sum_eq_zero fun j _ => (hn ⟨(rU.rep j).val, (rU.rep j).property⟩).elim

end Langlands.Shimura.KottwitzLocal
