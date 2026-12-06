import Langlands.Automorphic.Unramified.CyclicWeakInductionGammaFromEquations
import Langlands.BaseChange.CyclicInductionPairEulerFromGammaOrder
import Langlands.Global.FiniteAdelicGL.BlockInductionNormalization
import Langlands.Representation.RankinSelberg.AnalyticTemperedLFactor

/-! # The finite Euler polynomial comparison for tempered cuspidal components -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uF uE uV uW uI

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Automorphic Automorphic.CuspidalOperatorRealization
open Correspondence CompletionPadic HeckeFunctionalEquation LocalFactor RankinSelberg
open HarmonicAnalysis
open scoped NumberField

namespace AutomorphicTwistSetup

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
variable {ψ : UnitaryAdditiveCharacter (Adeles F)} {r t : ℕ}

local instance rationalAddCommGroup (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance continuousAddCommGroup (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance smoothAddCommGroup (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance automorphicFormsAddCommGroup (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance localAddCommGroup {n : ℕ} {v : FinitePlace F}
    (A : LocalRealization F n v) : AddCommGroup A.Space := Submodule.addCommGroup _

private theorem localClass_of_trivialTwist {a : ℕ} {S : CuspidalOperatorRealization F a}
    (P : CuspidalSpectralPresentation.{uF, uV} S) (hP : HasIrreducibleAdmissibleComponents P)
    (χ : HeckeCharacter F) (v : FinitePlace F)
    (hχ : quasicharacterBase v (χ.finiteComponent v) = 1) :
    localClass (P.heckeDeterminantTwist χ)
      (P.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ hP) v = localClass P hP v := by
  let hQ := P.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ hP
  have h := P.isCharacterTwist_heckeDeterminantTwist_padicClass χ v
    (hP v).1 (hP v).2 (hQ v).1 (hQ v).2
  rw [hχ] at h
  exact h.unique (isCharacterTwist_one _)

private theorem symmetricLPolynomial_of_class
    {S : CuspidalOperatorRealization F r} {T : CuspidalOperatorRealization F t}
    (P : CuspidalSpectralPresentation.{uF, uV} S) (Q : CuspidalSpectralPresentation.{uF, uV} T)
    (hP : HasIrreducibleAdmissibleComponents P) (hQ : HasIrreducibleAdmissibleComponents Q)
    (v : FinitePlace F) (ψv : NontrivialAdditiveCharacter (padicField v))
    (ν : PadicAbelian.SelfDualHaar (padicField v).canonicalTopologicalData ψv)
    {B : Polynomial ℂ} (hB : IsAutomorphicPairLPolynomial (padicField v) ψv ν.val
      (localClass P hP v) (localClass Q hQ v) B) :
    IsPadicSymmetricLPolynomial (padicField v) ψv ν.val
      (P.localComponent v).representation (Q.localComponent v).representation B := by
  let X := (P.localComponent v).padicObject (hP v).1 (hP v).2
  let Y := (Q.localComponent v).padicObject (hQ v).1 (hQ v).2
  have hL := (isAutomorphicPairLPolynomial_iff (padicField v) X Y X.obj Y.obj
    (Representation.Equiv.refl _) (Representation.Equiv.refl _)).mp hB
  exact hL.isPadicSymmetricLPolynomial (ν := ν)
    (CuspidalPairPartialGamma.localGenericity F r S P v (hP v).1 (hP v).2 ψv)
    (CuspidalPairPartialGamma.localGenericity F t T Q v (hQ v).1 (hQ v).2 ψv)

/-- The untwisted finite data certify the actual forward and dual JPSS
polynomials of the supplied presentations. -/
theorem finiteData_one_lPolynomial_specs
    (D : AutomorphicTwistSetup.{uF, uV} ψ r t) (v : FinitePlace F) :
    IsPadicSymmetricLPolynomial (padicField v) (D.additive v) (D.measure v)
      (D.P.localComponent v).representation (D.P'.localComponent v).representation (D.finiteData 1 v).1 ∧
    IsPadicSymmetricLPolynomial (padicField v) (D.additive v) (D.measure v)
      (D.Pd.localComponent v).representation (D.Pd'.localComponent v).representation (D.finiteData 1 v).2.1 := by
  obtain ⟨h, hd, _⟩ := D.finiteData_specs 1 v
  have hOne : quasicharacterBase v ((1 : HeckeCharacter F).finiteComponent v) = 1 := by
    apply DFunLike.ext
    intro a
    rfl
  rw [localClass_of_trivialTwist D.P D.h 1 v hOne] at h
  have hInv : quasicharacterBase v (((1 : HeckeCharacter F)⁻¹).finiteComponent v) = 1 := by
    apply DFunLike.ext
    intro a
    change (1 : ℂˣ)⁻¹ = 1
    exact inv_one
  rw [localClass_of_trivialTwist D.Pd D.hd 1⁻¹ v hInv] at hd
  let ν : PadicAbelian.SelfDualHaar (padicField v).canonicalTopologicalData (D.additive v) :=
    ⟨D.measure v, D.measure_spec v⟩
  exact ⟨symmetricLPolynomial_of_class D.P D.P' D.h D.h' v (D.additive v) ν h,
    symmetricLPolynomial_of_class D.Pd D.Pd' D.hd D.hd' v (D.additive v) ν hd⟩

/-- Both supplied forward local components are tempered at this place. -/
def IsTemperedAt (D : AutomorphicTwistSetup.{uF, uV} ψ r t) (v : FinitePlace F) : Prop :=
  let T := (padicField v).canonicalTopologicalData
  T.IsTempered (D.P.localComponent v).representation ∧
    T.IsTempered (D.P'.localComponent v).representation

private theorem isTempered_localContragredient
    {a : ℕ} {S Sd : CuspidalOperatorRealization F a}
    (hSd : Sd.realization.IsContragredientOf S.realization)
    (P : CuspidalSpectralPresentation.{uF, uV} S) (Pd : CuspidalSpectralPresentation.{uF, uV} Sd)
    (hP : HasIrreducibleAdmissibleComponents P) (hPd : HasIrreducibleAdmissibleComponents Pd)
    (v : FinitePlace F)
    (ht : (padicField v).canonicalTopologicalData.IsTempered (P.localComponent v).representation) :
    (padicField v).canonicalTopologicalData.IsTempered (Pd.localComponent v).representation := by
  let T := (padicField v).canonicalTopologicalData
  let := T.topology
  let := T.generalLinearTopologicalGroup (a + 1)
  obtain ⟨e⟩ := cuspidalContragredientLocalCompatibility F a S Sd hSd P Pd v
    (hP v).1 (hP v).2 (hPd v).1 (hPd v).2
  exact (T.isTempered_iff_of_equiv e).mpr ht.smoothContragredient

private theorem finiteData_one_poleFree (D : AutomorphicTwistSetup.{uF, uV} ψ r t)
    (v : FinitePlace F) (ht : D.IsTemperedAt v) :
    (∀ x : ℂ, ‖x‖ < 1 → (D.finiteData 1 v).1.eval x ≠ 0) ∧
      (∀ x : ℂ, ‖x‖ < 1 → (D.finiteData 1 v).2.1.eval x ≠ 0) := by
  let ν : PadicAbelian.SelfDualHaar (padicField v).canonicalTopologicalData (D.additive v) :=
    ⟨D.measure v, D.measure_spec v⟩
  let P := analyticTemperedLPolynomialData (padicField v) (D.additive v) ν
    (D.P.localComponent v).representation (D.P'.localComponent v).representation
    (D.h v).1 ht.1 (D.h' v).1 ht.2
  let Pd := analyticTemperedLPolynomialData (padicField v) (D.additive v) ν
    (D.Pd.localComponent v).representation (D.Pd'.localComponent v).representation
    (D.hd v).1 (isTempered_localContragredient D.hTd D.P D.Pd D.h D.hd v ht.1)
    (D.hd' v).1 (isTempered_localContragredient D.hTd' D.P' D.Pd' D.h' D.hd' v ht.2)
  obtain ⟨h, hd⟩ := D.finiteData_one_lPolynomial_specs v
  rw [h.unique P.spec, hd.unique Pd.spec]
  exact ⟨P.poleFree, Pd.poleFree⟩

private theorem order_finiteData_one_gamma (D : AutomorphicTwistSetup.{uF, uV} ψ r t)
    (v : FinitePlace F) (s : ℂ) :
    meromorphicOrderAt (D.localFactors 1 (.inr v)).gamma s =
      meromorphicOrderAt (rationalSpectralValue (residueCardinality v)
        (rationalGammaExpression (residueReflection (padicField v))
          (D.finiteData 1 v).2.2.1 (D.finiteData 1 v).2.2.2
          (D.finiteData 1 v).1 (D.finiteData 1 v).2.1)) s := by
  have hPd := (D.finiteData_specs 1 v).2.1.ne_zero
  exact (meromorphicOrderAt_congr (rationalSpectralValue_eventuallyEq_polynomialGammaExpression
    (residueCardinality v) (FinitePairFactorChoice.one_lt_residueCardinality v)
    (residueReflection (padicField v)) (D.finiteData 1 v).2.2.1 (coe_residueReflection (padicField v))
    (D.finiteData 1 v).2.2.2 (D.finiteData 1 v).1 (D.finiteData 1 v).2.1 hPd s)).symm

end AutomorphicTwistSetup

open AdelicFunctoriality AutomorphicTwistSetup
open NumberField IsDedekindDomain _root_.Polynomial

/-- At chosen places with tempered local components, the local gamma-order
comparison for the two setups gives the identity of their forward Euler
polynomials, with substitution by the relative residue degree. -/
def TemperedCuspidalPairEulerFromGammaOrderStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    {ψF : UnitaryAdditiveCharacter (Adeles F)} {ψE : UnitaryAdditiveCharacter (Adeles E)}
    {r t m n : ℕ} {I : Type uI} [Fintype I]
    (D : AutomorphicTwistSetup.{uF, uV} ψF r t)
    (A : I → AutomorphicTwistSetup.{uE, uW} ψE m n)
    (v : FinitePlace F) (w : FinitePlacesAbove E v),
    D.IsTemperedAt v → (∀ i, (A i).IsTemperedAt w.1) →
    (∀ s : ℂ, meromorphicOrderAt (D.localFactors 1 (.inr v)).gamma s =
      ∑ i, meromorphicOrderAt ((A i).localFactors 1 (.inr w.1)).gamma s) →
    (D.finiteData 1 v).1 =
      ∏ i, ((A i).finiteData 1 w.1).1.comp (X ^ w.1.asIdeal.inertiaDeg (𝓞 F))

set_option maxHeartbeats 1500000 in
theorem temperedCuspidalPairEulerFromGammaOrder :
    TemperedCuspidalPairEulerFromGammaOrderStatement.{uF, uE, uV, uW, uI} := by
  classical
  intro F E _ _ _ _ _ _ _ ψF ψE r t m n I _ D A v w ht hAt hOrder
  let : w.1.asIdeal.LiesOver v.asIdeal := w.2
  have hq : residueCardinality w.1 = residueCardinality v ^ w.1.asIdeal.inertiaDeg (𝓞 F) := by
    unfold residueCardinality
    rw [canonicalResidueCardinality_eq_absNorm, canonicalResidueCardinality_eq_absNorm]
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal).symm
  have hF := (D.finiteData_specs 1 v).1.coeff_zero
  have hE (i : I) := ((A i).finiteData_specs 1 w.1).1.coeff_zero
  have hFree := D.finiteData_one_poleFree v ht
  have hFreeE (i : I) := (A i).finiteData_one_poleFree w.1 (hAt i)
  apply BaseChange.cyclicInductionPairEulerFromGammaOrder Finset.univ
    (FinitePairFactorChoice.one_lt_residueCardinality v)
    (FinitePairFactorChoice.one_lt_residueCardinality w.1) hq
    (residueReflection (padicField v)) (residueReflection (padicField w.1))
    (coe_residueReflection (padicField v)) (coe_residueReflection (padicField w.1))
    (D.finiteData 1 v).2.2.1 (D.finiteData 1 v).2.2.2
    (fun i => ((A i).finiteData 1 w.1).2.2.1) (fun i => ((A i).finiteData 1 w.1).2.2.2)
    (D.finiteData 1 v).1 (D.finiteData 1 v).2.1
    (fun i => ((A i).finiteData 1 w.1).1) (fun i => ((A i).finiteData 1 w.1).2.1)
    hF (fun i _ => hE i) hFree.1 hFree.2
    (fun i _ => (hFreeE i).1) (fun i _ => (hFreeE i).2)
  intro s
  simpa only [order_finiteData_one_gamma] using hOrder s

end Langlands.Global.CuspidalPairFunctionalEquation
