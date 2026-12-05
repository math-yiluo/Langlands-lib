import Langlands.BaseChange.EllipticDiscreteTraceSeparationStatement
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Twist.SubquotientProof
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Central character reduction for elliptic trace identities -/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands MeasureTheory _root_.Polynomial
open scoped BigOperators NNReal

universe u uI uV uW

section CentralCharacter

variable {F : Type u} [Field F] [CharZero F] {n : ℕ}
  [TopologicalSpace (GeneralLinear n F)] [IsTopologicalGroup (GeneralLinear n F)]
  [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [TotallyDisconnectedSpace (GeneralLinear n F)] [MeasurableSpace (GeneralLinear n F)]
  [BorelSpace (GeneralLinear n F)]

local notation "G" => GeneralLinear n F
local notation "Z" => Subgroup.center G

/-- A finite relation of traces on regular elliptic tests can be restricted to the terms with
exactly the central character of the reference trace. -/
theorem ellipticTraceSum_sameCentralCharacter (μ : Measure G) [μ.IsHaarMeasure]
    {I : Type uI} [Fintype I] {V : I → Type uV} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : ∀ i, Representation ℂ G (V i)) (π : Representation ℂ G W)
    (hρ : ∀ i, IsAdmissible (ρ i)) (hπ : IsAdmissible π)
    (ωρ : I → Z →* ℂˣ) (ωπ : Z →* ℂˣ)
    (hωρ : ∀ i (z : Z) v, ρ i z v = (ωρ i z : ℂ) • v)
    (hωπ : ∀ (z : Z) v, π z v = (ωπ z : ℂ) • v)
    (a : I → ℂ) (h : ∀ f : SchwartzBruhat G, IsEllipticSupported f →
      Character.distribution μ π hπ f = ∑ i, a i * Character.distribution μ (ρ i) (hρ i) f)
    (f : SchwartzBruhat G) (hf : IsEllipticSupported f) :
    letI := Classical.decEq (Z →* ℂˣ)
    Character.distribution μ π hπ f =
      ∑ i ∈ Finset.univ.filter (fun i => ωρ i = ωπ), a i * Character.distribution μ (ρ i) (hρ i) f := by
  classical
  let char (ω : Z →* ℂˣ) := Units.coeHom ℂ |>.comp ω
  let b (i : I) := a i * Character.distribution μ (ρ i) (hρ i) f
  let bπ := Character.distribution μ π hπ f
  have htranslate (z : Z) :
      char ωπ z * bπ = ∑ i, char (ωρ i) z * b i := by
    have ht : IsEllipticSupported (Hecke.TestFunction.leftTranslate (z : G) f) := by
      intro g hg
      have hg' : IsRegularElliptic ((z : G)⁻¹ * g) := hf _ hg
      simpa using isRegularElliptic_center_mul hg' z
    have he := h _ ht
    rw [distribution_leftTranslate_of_scalar μ π hπ _ _ (hωπ z)] at he
    simp_rw [distribution_leftTranslate_of_scalar μ (ρ _) (hρ _) _ _ (hωρ _ z)] at he
    simpa only [char, MonoidHom.comp_apply, Units.coeHom_apply, bπ, b, mul_left_comm] using he
  let span := Finsupp.linearCombination ℂ (fun χ : Z →* ℂ => (χ : Z → ℂ))
  have hspan : span (Finsupp.single (char ωπ) bπ) =
      span (∑ i, Finsupp.single (char (ωρ i)) (b i)) := by
    ext z
    simp only [span, map_sum, Finsupp.linearCombination_single, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simpa only [mul_comm] using htranslate z
  have hfinsupp := (linearIndependent_monoidHom Z ℂ).finsuppLinearCombination_injective hspan
  have hcoeff := DFunLike.congr_fun hfinsupp (char ωπ)
  have hchar : Function.Injective char := fun ω ω' he => MonoidHom.ext fun z =>
    Units.ext (DFunLike.congr_fun he z)
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, ite_true, hchar.eq_iff] at hcoeff
  rw [Finset.sum_filter]
  change bπ = ∑ i, if ωρ i = ωπ then b i else 0
  exact hcoeff

end CentralCharacter

section Normalization

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "G" => GeneralLinear n F
local notation "Z" => Subgroup.center G
local notation "ν" => determinantNorm F n

private def originalCentralCharacter {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {s : ℝ} (c : UnitaryCentralCharacter (realPowerTwist ν (-s) ρ)) :
    Z →* ℂˣ :=
  (realPowerCharacter ν s).comp (Subgroup.center G).subtype * c.character

private theorem originalCentralCharacter_acts {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {s : ℝ} (c : UnitaryCentralCharacter (realPowerTwist ν (-s) ρ))
    (z : Z) (v : V) : ρ z v = (originalCentralCharacter c z : ℂ) • v := by
  calc
    ρ z v = realPowerTwist ν s (realPowerTwist ν (-s) ρ) z v :=
      congrArg (fun R : Representation ℂ G V => R z v) (realPowerTwist_cancel_neg ν s ρ).symm
    _ = _ := by
      change (realPowerCharacter ν s (z : G) : ℂ) • (realPowerTwist ν (-s) ρ) z v = _
      rw [c.acts, smul_smul]
      rfl

private theorem norm_originalCentralCharacter {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {s : ℝ} (c : UnitaryCentralCharacter (realPowerTwist ν (-s) ρ))
    (z : Z) : ‖(originalCentralCharacter c z : ℂ)‖ = ((ν z : ℝ≥0) : ℝ) ^ s := by
  simp only [originalCentralCharacter, MonoidHom.mul_apply, MonoidHom.comp_apply,
    Subgroup.coe_subtype, Units.val_mul, norm_mul, c.norm_eq_one, mul_one,
    coe_realPowerCharacter, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]

private theorem exponent_eq_of_originalCentralCharacter_eq (hn : 0 < n)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W} {t s : ℝ}
    (cρ : UnitaryCentralCharacter (realPowerTwist ν (-t) ρ))
    (cπ : UnitaryCentralCharacter (realPowerTwist ν (-s) π))
    (h : originalCentralCharacter cρ = originalCentralCharacter cπ) : t = s := by
  let ϖ : Fˣ := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  let z : Z := GeneralLinear.scalarToCenter ϖ
  let q : ℝ := LocalField.residueCardinality F
  have hq : 1 < q := by
    dsimp only [q]
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have hb : ((ν z : ℝ≥0) : ℝ) = q⁻¹ ^ n := by
    rw [determinantNorm_coe]
    change LocalField.residueNormalizedAbsoluteValue F
      ((GeneralLinear.determinant (GeneralLinear.scalar ϖ : G) : Fˣ) : F) = _
    rw [GeneralLinear.determinant, GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar,
      Fintype.card_fin, Units.val_pow_eq_pow_val, map_pow]
    change LocalField.residueNormalizedAbsoluteValue F (LocalField.uniformizer F) ^ n = _
    rw [LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]
  have hb₀ : 0 < ((ν z : ℝ≥0) : ℝ) := by rw [hb]; exact pow_pos (inv_pos.mpr (by linarith)) _
  have hb₁ : ((ν z : ℝ≥0) : ℝ) < 1 := by
    rw [hb]
    exact pow_lt_one₀ (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hq) hn.ne'
  apply (Real.strictAnti_rpow_of_base_lt_one hb₀ hb₁).injective
  change ((ν z : ℝ≥0) : ℝ) ^ t = ((ν z : ℝ≥0) : ℝ) ^ s
  rw [← norm_originalCentralCharacter cρ z, ← norm_originalCentralCharacter cπ z, h]

private def realPowerWeightedTest (s : ℝ) (f : SchwartzBruhat G) : SchwartzBruhat G := by
  let χ := realPowerCharacter ν s
  have hloc : IsLocallyConstant (fun g : G => (χ g : ℂ)) :=
    (determinantNorm_isLocallyConstant F n).comp (fun a : ℝ≥0ˣ => ((((a : ℝ≥0) : ℝ) ^ s : ℝ) : ℂ))
  exact ⟨fun g => (χ g : ℂ) * f g, hloc.comp₂ f.locallyConstant (· * ·),
    f.hasCompactSupport.mul_left⟩

private theorem distribution_realPowerTwist
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (s : ℝ) (h' : IsAdmissible (realPowerTwist ν s ρ))
    (f : SchwartzBruhat G) :
    Character.distribution μ (realPowerTwist ν s ρ) h' f =
      Character.distribution μ ρ hρ (realPowerWeightedTest s f) := by
  rw [Character.distribution_apply, Character.distribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  simp only [Character.finiteRankIntegratedAction_coe]
  ext x
  rw [Hecke.integratedAction_apply, Hecke.integratedAction_apply]
  congr 1
  ext g
  simp only [Hecke.actionIntegrand_apply]
  change f g • ((realPowerCharacter ν s g : ℂ) • ρ g x) =
    ((realPowerCharacter ν s g : ℂ) * f g) • ρ g x
  rw [smul_smul, mul_comm (f g)]

end Normalization

/-- The common-central-character square-integrable case of regular elliptic trace separation. -/
def EllipticSquareIntegrableTraceSeparationInput : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (I : Type uI) [Fintype I] (V : I → Type uV) [∀ i, AddCommGroup (V i)]
      [∀ i, Module ℂ (V i)] (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (ρ : (i : I) → Representation ℂ (GeneralLinear n F) (V i))
      (π : Representation ℂ (GeneralLinear n F) W)
      (hρ : ∀ i, IsAdmissible (ρ i)) (hπ : IsAdmissible π),
      (∀ i, (ρ i).IsIrreducible) → π.IsIrreducible →
      (∀ i, IsSquareIntegrable (ρ i)) → IsSquareIntegrable π →
      ∀ (cρ : ∀ i, UnitaryCentralCharacter (ρ i)) (cπ : UnitaryCentralCharacter π),
        (∀ i, (cρ i).character = cπ.character) →
        ∀ a : I → ℂ,
          (∀ f : SchwartzBruhat (GeneralLinear n F), IsEllipticSupported f →
            Character.distribution μ π hπ f =
              ∑ i, a i * Character.distribution μ (ρ i) (hρ i) f) →
          ∃ i, Nonempty (π.Equiv (ρ i))

/-- Separating square-integrable traces with one unitary central character suffices for the
essentially square-integrable case. -/
theorem ellipticDiscreteTraceSeparation_of_squareIntegrable
    (hsep : EllipticSquareIntegrableTraceSeparationInput.{u, uI, uV, uW}) :
    EllipticDiscreteTraceSeparationStatement.{u, uI, uV, uW} := by
  classical
  intro F _ _ _ _ _ n hn
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let G := GeneralLinear n F
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ _ I _ V _ _ W _ _ ρ π hρ hπ hirρ hirπ hesρ hesπ a h
  obtain ⟨s, hsqπ⟩ := hesπ
  choose t hsqρ using hesρ
  let ν := determinantNorm F n
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  obtain ⟨μZ, hμZ⟩ := exists_isHaarMeasure_centralQuotient F n
  obtain ⟨cπ, _⟩ := (hsqπ μZ).2
  choose cρ _ using fun i => (hsqρ i μZ).2
  let ωπ := originalCentralCharacter cπ
  let ωρ (i : I) := originalCentralCharacter (cρ i)
  let J := {i : I // ωρ i = ωπ}
  let _ : Fintype J := Subtype.fintype _
  let π₀ := realPowerTwist ν (-s) π
  let ρ₀ (j : J) := realPowerTwist ν (-s) (ρ j.1)
  have ht (j : J) : t j.1 = s :=
    exponent_eq_of_originalCentralCharacter_eq hn (cρ j.1) cπ j.2
  have hsqρ₀ (j : J) : IsSquareIntegrable (ρ₀ j) := by
    change IsSquareIntegrable (realPowerTwist ν (-s) (ρ j.1))
    rw [← ht j]
    exact hsqρ j.1
  let cρ₀ (j : J) : UnitaryCentralCharacter (ρ₀ j) :=
    { character := cπ.character
      isOpen_ker := cπ.isOpen_ker
      norm_eq_one := cπ.norm_eq_one
      acts := fun z v => by
        change (realPowerCharacter ν (-s) (z : G) : ℂ) • ρ j.1 z v = _
        rw [originalCentralCharacter_acts (cρ j.1)]
        change _ • (ωρ j.1 z : ℂ) • v = _
        have hj : ωρ j.1 = ωπ := j.2
        rw [hj, smul_smul]
        change ((realPowerCharacter ν (-s) (z : G) * (realPowerCharacter ν s (z : G) *
          cπ.character z) : ℂˣ) : ℂ) • v = _
        rw [← mul_assoc, realPowerCharacter_neg, MonoidHom.inv_apply, inv_mul_cancel, one_mul] }
  have htr (f : SchwartzBruhat G) (hf : IsEllipticSupported f) :
      Character.distribution μ π₀ hsqπ.isAdmissible f =
        ∑ j : J, a j.1 * Character.distribution μ (ρ₀ j) (hsqρ₀ j).isAdmissible f := by
    let f' := realPowerWeightedTest (-s) f
    have hπ₀ : Character.distribution μ π₀ hsqπ.isAdmissible f =
        Character.distribution μ π hπ f' :=
      distribution_realPowerTwist μ π hπ (-s) hsqπ.isAdmissible f
    have hterm (j : J) : Character.distribution μ (ρ₀ j) (hsqρ₀ j).isAdmissible f =
        Character.distribution μ (ρ j.1) (hρ j.1) f' :=
      distribution_realPowerTwist μ (ρ j.1) (hρ j.1) (-s) (hsqρ₀ j).isAdmissible f
    rw [hπ₀]
    simp_rw [hterm]
    have hf' : IsEllipticSupported f' := fun g hg => hf g (right_ne_zero_of_mul hg)
    have hsum := ellipticTraceSum_sameCentralCharacter μ ρ π hρ hπ ωρ ωπ
      (fun i => originalCentralCharacter_acts (cρ i)) (originalCentralCharacter_acts cπ) a h f' hf'
    rw [hsum]
    exact Finset.sum_subtype _ (fun _ => by simp) _
  obtain ⟨j, ⟨e⟩⟩ := hsep F n hn μ J (fun j => V j.1) W ρ₀ π₀
    (fun j => (hsqρ₀ j).isAdmissible) hsqπ.isAdmissible
    (fun j => (isIrreducible_twist_iff _ _).2 (hirρ j.1))
    ((isIrreducible_twist_iff _ _).2 hirπ)
    hsqρ₀ hsqπ cρ₀ cπ (fun _ => rfl) (fun j => a j.1) htr
  refine ⟨j.1, ⟨?_⟩⟩
  have e' := realPowerTwistEquiv ν s e
  change (realPowerTwist ν s (realPowerTwist ν (-s) π)).Equiv
    (realPowerTwist ν s (realPowerTwist ν (-s) (ρ j.1))) at e'
  simpa only [realPowerTwist_cancel_neg] using e'

end Langlands.BaseChange
