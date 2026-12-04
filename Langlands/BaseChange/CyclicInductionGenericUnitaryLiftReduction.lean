import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftStatement
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement
import Langlands.BaseChange.CyclicInductionGaloisRegularLiftStatement
import Langlands.BaseChange.CyclicInductionTwistLiftProof
import Langlands.Representation.Classification.LocalFieldUnitaryGenericStatement
import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers
import Langlands.Representation.Clifford.Twist

/-!
# `κ`-lifts of generic unitary representations from the lifts of discrete series

`CyclicInductionGenericUnitaryLiftReductionStatement`: the lift of discrete series
(`CyclicInductionDiscreteSeriesLiftStatement`), the temperedness of these lifts
(`CyclicInductionDiscreteSeriesTemperedStatement`), Henniart–Herb's Theorem 5.6
(`CyclicInductionGaloisRegularLiftStatement`) and three statements of the classification of
generic unitary representations imply `CyclicInductionGenericUnitaryLiftStatement`. The module
proves this implication (`cyclicInductionGenericUnitaryLift_of_inputs`); the six inputs are
premises, not theorems of this module. The argument follows Henniart–Lemaire (2010), 2.9:
write `τ ≅ η₁ν^{s₁} × ⋯ × η_rν^{s_r}`, check Galois regularity on the exponents, lift each `η_a`
and twist the lift by `ν^{s_a}` (Henniart–Herb 4.5 (b), `IsKappaLift.realPowerTwist`), apply
Theorem 5.6, and obtain unitarity from Tadić's classification. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear

universe u v uV uW

/-- The lift of discrete series, the temperedness of these lifts, Henniart–Herb's Theorem 5.6,
the exhaustion of generic unitary representations, the irreducibility of products of two twisted
square-integrable representations with close exponents and the unitarity of Hermitian symmetric
products of tempered representations imply the `κ`-lift of generic unitary representations. The
universe `max v uW` is that of the square-integrable blocks given by the exhaustion. -/
def CyclicInductionGenericUnitaryLiftReductionStatement : Prop :=
  CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, max v uW} →
  CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, max v uW} →
  CyclicInductionGaloisRegularLiftStatement.{u, v, uV, max v uW} →
  Classification.LocalFieldUnitaryGenericExhaustionStatement.{v, uW} →
  Classification.LocalFieldSquareIntegrablePairIrreducibilityStatement.{v, max v uW} →
  Classification.LocalFieldTemperedHermitianProductUnitarityStatement.{u, uV} →
  CyclicInductionGenericUnitaryLiftStatement.{u, v, uV, uW}

/-- Lifts of the blocks `η_a` chosen consistently: isomorphic blocks of equal rank receive the
same lift after reindexing, so that a Hermitian symmetric family `(η_a, s_a)` gives a Hermitian
symmetric family `(π_a, s_a)`. -/
theorem exists_consistent_kappaLifts
    (hDS : CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    {σ₀ : E ≃ₐ[F] E} {d m : ℕ} (hcyc : IsCyclicAlgebra σ₀ d) {κ : Fˣ →* Circle}
    (hκ : Continuous κ) (hker : κ.ker = LocalClassField.normSubgroup F E)
    (b : Module.Basis (Fin d) F E) (ef : ℕ → E) (hef0 : ∀ n, ef n ≠ 0)
    (hefpar : ∀ n, σ₀ (ef n) = (-1) ^ (n * (d - 1)) * ef n)
    (B : BlockShape m) {X : Fin B.length → Type uW} [∀ a, AddCommGroup (X a)]
    [∀ a, Module ℂ (X a)] (η : ∀ a, Representation ℂ (GeneralLinear (B.size a) E) (X a))
    (hη : ∀ a, (η a).IsIrreducible ∧ IsSquareIntegrable (η a)) (s : Fin B.length → ℝ)
    (hsym : Classification.HasHermitianSymmetricExponents B η s) :
    ∃ (V1 : Fin B.length → Type uV) (_ : ∀ a, AddCommGroup (V1 a)) (_ : ∀ a, Module ℂ (V1 a))
      (π1 : ∀ a, Representation ℂ (GeneralLinear (B.size a * d) F) (V1 a))
      (hπ1 : ∀ a, IsAdmissible (π1 a)) (A1 : ∀ a, Module.End ℂ (V1 a)) (c1 : Fin B.length → ℂ),
      (∀ a, (π1 a).IsIrreducible) ∧
      (∀ a,
        haveI := LocalFieldTopology.generalLinear_t2Space F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_t2Space E (B.size a)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size a)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size a)
        IsKappaLift b κ σ₀ (ef (B.size a)) (η a) (hη a).2.isAdmissible (π1 a) (hπ1 a) (A1 a)
          (c1 a)) ∧
      Classification.HasHermitianSymmetricExponents (scaledBlockShape B d hcyc.pos) π1 s := by
  classical
  let R : Fin B.length → Fin B.length → Prop := RankEquivalent B.size η
  let rep : Fin B.length → Fin B.length := fun a =>
    (Finset.univ.filter (R a)).min' ⟨a, by simp [R, rankEquivalent_refl B.size η a]⟩
  have hrep : ∀ a, R a (rep a) := fun a =>
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hrep_eq : ∀ a a', R a a' → rep a = rep a' := by
    intro a a' haa'
    have hset : Finset.univ.filter (R a) = Finset.univ.filter (R a') := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => rankEquivalent_trans B.size η (rankEquivalent_symm B.size η haa') hx,
        fun hx => rankEquivalent_trans B.size η haa' hx⟩
    simp only [rep]
    congr 1
  choose hsz hiso using hrep
  choose V iV mV π0 hπ0 A0 c0 hP using fun r : Fin B.length =>
    hDS F E σ₀ d (B.size r) hcyc (B.positive r) κ hκ hker b (ef (B.size r)) (hef0 _)
      (hefpar _) (X r) (η r) (hη r).1 (hη r).2
  have hadm : ∀ a, IsAdmissible ((π0 (rep a)).comp (GeneralLinear.reindex (R := F)
      (finCongr (congrArg (· * d) (hsz a)))).toMonoidHom) := fun a =>
    isAdmissible_comp_continuousMulEquiv (π0 (rep a))
      (GeneralLinear.reindexContinuous (R := F) (finCongr (congrArg (· * d) (hsz a))))
      (hπ0 (rep a))
  refine ⟨fun a => V (rep a), fun a => iV (rep a), fun a => mV (rep a),
    fun a => (π0 (rep a)).comp (GeneralLinear.reindex (R := F)
      (finCongr (congrArg (· * d) (hsz a)))).toMonoidHom,
    hadm, fun a => A0 (rep a), fun a => c0 (rep a), ?_, ?_, ?_⟩
  · intro a
    exact (isIrreducible_comp_continuousMulEquiv_iff (π0 (rep a))
      (GeneralLinear.reindexContinuous (R := F) (finCongr (congrArg (· * d) (hsz a))))).mpr
        (hP (rep a)).1
  · intro a
    have hτa : IsAdmissible ((η (rep a)).comp (GeneralLinear.reindex (R := E)
        (finCongr (hsz a))).toMonoidHom) :=
      isAdmissible_comp_continuousMulEquiv (η (rep a))
        (GeneralLinear.reindexContinuous (R := E) (finCongr (hsz a))) (hη (rep a)).2.isAdmissible
    have h1 := isKappaLift_comp_reindex ef (hsz a) hτa (hadm a) (hP (rep a)).2.2.2
    exact isKappaLift_of_equiv_left (hη a).2.isAdmissible (hiso a).some.symm h1
  · obtain ⟨e, he⟩ := hsym
    refine ⟨e, fun a => ⟨(he a).1, ?_⟩⟩
    obtain ⟨hab, hφ⟩ := (he a).2
    have hreq : rep (e a) = rep a := (hrep_eq a (e a) ⟨hab, hφ⟩).symm
    exact ⟨congrArg (· * d) hab, nonempty_equiv_comp_reindex_of_eq (fun r => B.size r * d) π0
      hreq (congrArg (· * d) (hsz a)) (congrArg (· * d) (hsz (e a))) (congrArg (· * d) hab)⟩

/-- The generic unitary `κ`-lift from the lift of discrete series, the temperedness of these lifts,
Henniart–Herb's Theorem 5.6 and the three classification statements. -/
theorem cyclicInductionGenericUnitaryLift_of_inputs :
    CyclicInductionGenericUnitaryLiftReductionStatement.{u, v, uV, uW} := by
  intro hDS hT hThm hCL1 hCL2 hCL3 F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm κ hκ hker b e₀ he₀
    hpar₀ W _ _ τ hτ hunit hgen
  have : CharZero E := charZero_of_algebra (F := F)
  obtain ⟨B, X, iX, mX, η, s, hη, hs, hsym, ⟨eτ⟩⟩ := hCL1 E m W τ hunit hgen
  choose ef hef0 hefpar using fun n : ℕ => exists_ne_zero_sign_eigenvector hcyc n
  obtain ⟨h, hh⟩ := exists_unit_mul_prod_eq hcyc B (fun a => ef (B.size a)) (fun a => hef0 _)
    (fun a => hefpar _) e₀ he₀ hpar₀
  obtain ⟨V1, iV1, mV1, π1, hπ1, A1, c1, hπ1irr, hlift1, hsym1⟩ :=
    exists_consistent_kappaLifts hDS hcyc hκ hker b ef hef0 hefpar B η hη s hsym
  have htemp : ∀ a, IsTemperedRep (π1 a) := fun a =>
    hT F E σ₀ d (B.size a) hcyc (B.positive a) κ hκ hker b (ef (B.size a)) (hef0 _) (hefpar _)
      (X a) (η a) (V1 a) (π1 a) (hπ1 a) (A1 a) (c1 a) (hη a).1 (hη a).2 (hπ1irr a) (hlift1 a)
  have hτ2 : ∀ a, IsAdmissible (realPowerTwist (determinantNorm E (B.size a)) (s a) (η a)) :=
    fun a => (isAdmissible_twist_iff _ _ (isOpen_ker_realPowerCharacter _
      (isOpen_determinantNorm_ker E _) (s a))).2 (hη a).2.isAdmissible
  have hπ2 : ∀ a, IsAdmissible
      (realPowerTwist (determinantNorm F (B.size a * d)) (s a) (π1 a)) :=
    fun a => (isAdmissible_twist_iff _ _ (isOpen_ker_realPowerCharacter _
      (isOpen_determinantNorm_ker F _) (s a))).2 (hπ1 a)
  have hlift2 := fun a => IsKappaLift.realPowerTwist (hlift1 a) (s a) (hτ2 a) (hπ2 a)
  have hτ2irr : ∀ a, (realPowerTwist (determinantNorm E (B.size a)) (s a) (η a)).IsIrreducible :=
    fun a => (isIrreducible_twist_iff _ _).mpr (hη a).1
  have hτ2esi : ∀ a,
      IsEssentiallySquareIntegrable (realPowerTwist (determinantNorm E (B.size a)) (s a) (η a)) :=
    fun a => (hη a).2.isEssentiallySquareIntegrable.realPowerTwist (s a)
  have hπ2irr : ∀ a,
      (realPowerTwist (determinantNorm F (B.size a * d)) (s a) (π1 a)).IsIrreducible :=
    fun a => (isIrreducible_twist_iff _ _).mpr (hπ1irr a)
  have hτirr : τ.IsIrreducible := by
    obtain ⟨r, hr, ψ, hG⟩ := hgen
    exact (isIrreducible_comp_continuousMulEquiv_iff τ
      (GeneralLinear.reindexContinuous (R := E) (finCongr hr))).mp hG.1
  have hIτ2 := Clifford.isIrreducible_of_equiv eτ hτirr
  have hreg : IsGaloisRegularFamily σ₀ d B
      (fun a => realPowerTwist (determinantNorm E (B.size a)) (s a) (η a)) := by
    intro a a' _ k _
    dsimp only
    rw [realPowerTwist_comp_entrywiseAut]
    have hsa := hs a
    have hsa' := hs a'
    refine hCL2 E (B.size a) (B.size a') (B.positive a) (B.positive a') (X a) (X a') (η a)
      ((η a').comp (entrywiseAut (σ₀ ^ k) (B.size a')).toMonoidHom) (s a) (s a') (hη a).1
      (hη a).2 ((isIrreducible_comp_continuousMulEquiv_iff (η a')
        (entrywiseAutContinuous (σ₀ ^ k) (B.size a'))).mpr (hη a').1)
      (isSquareIntegrable_comp_continuousMulEquiv_of (η a')
        (entrywiseAutContinuous (σ₀ ^ k) (B.size a')) (hη a').2) ?_
    rw [abs_lt] at hsa hsa' ⊢
    constructor <;> linarith [hsa.1, hsa.2, hsa'.1, hsa'.2]
  obtain ⟨hπirr, hπgen, hπlift⟩ := hThm F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hpar₀ B
    (fun a => ef (B.size a)) (fun a => hef0 _) (fun a => hefpar _) h hh X
    (fun a => realPowerTwist (determinantNorm E (B.size a)) (s a) (η a)) hτ2 V1
    (fun a => realPowerTwist (determinantNorm F (B.size a * d)) (s a) (π1 a)) hπ2 A1 c1
    (fun a => ⟨hτ2irr a, hτ2esi a⟩) hπ2irr hlift2 hIτ2 hreg
  have hunitπ := hCL3 F (m * d) (scaledBlockShape B d hcyc.pos) V1 π1 s
    (fun a => ⟨hπ1irr a, htemp a⟩) hs hsym1
  exact ⟨_, _, _, _, _, _, _, hπirr, hunitπ, hπgen, isKappaLift_of_equiv_left hτ eτ hπlift⟩

end Langlands.BaseChange
