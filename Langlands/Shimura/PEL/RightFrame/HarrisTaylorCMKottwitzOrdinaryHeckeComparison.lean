import Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaReduction
import Langlands.Shimura.PEL.HarrisAutomorphicHeckeCohomologyCount
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicSpectralHecke
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFiniteTest
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFixedCohomologyHecke
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMatsushimaTrace

/-! # The finite Hecke comparison on ordinary automorphic cohomology -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField Langlands.Global Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped Classical DirectSum TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open KottwitzGlobal KottwitzReal KottwitzUnramified LevelHecke CompactOpenLevel

attribute [local instance 100] LieRing.ofAssociativeRing

section FiniteTest

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {τ : AlgebraInvolution ℚ A} {p₀ : ℕ} [Fact p₀.Prime]
  {J : CompactOpenLevel τ.FiniteAdelicPoints}
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (τ.PrimeToPoints p₀)}
  (hsplit : J.subgroup.map (τ.finiteAdelicPointsSplit p₀
      (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
    (Lp.comap (τ.dividingLocalMap p₀
      ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
  {K R : Type} [Field K] [Field R] [Algebra K R] [Algebra K ℂ]
  (s : Finset τ.FiniteAdelicPoints) (c : τ.FiniteAdelicPoints → K) (f : LevelHeckeAlgebra ℚ Lp)

/-- The finite convolution test as a single element of the global level Hecke algebra. -/
def ordinaryLevelHeckeElement (R : Type) [Field R] [CharZero R] [Algebra K R] :
    LevelHeckeAlgebra R J.subgroup :=
  levelHeckeCombination J R s c * splitLocalHeckeElement hsplit f

omit [Algebra K ℂ] in
theorem finiteTest_eq_ordinaryLevelHeckeElement [CharZero R] (ι : R →+* ℂ) :
    heckeConvolution ι (levelHeckeCombination J R s c) (splitLocalTest τ p₀ Kaway f) =
      fun y : τ.FiniteAdelicPoints => ι ((ordinaryLevelHeckeElement hsplit s c f R).val (y : _)) := by
  have hl := funext (splitLocalTest_eq_splitLocalHeckeElement hsplit ι f)
  rw [hl]
  exact funext (heckeConvolution_levelHecke ι (levelHeckeCombination J R s c)
    (splitLocalHeckeElement hsplit f))

theorem changeCoefficientRing_ordinaryLevelHeckeElement [CharZero R] (ι : R →+* ℂ)
    (hι : ι.comp (algebraMap K R) = algebraMap K ℂ) :
    changeCoefficientRing J.subgroup ι (ordinaryLevelHeckeElement hsplit s c f R) =
      ordinaryLevelHeckeElement hsplit s c f ℂ := by
  have hh : changeCoefficientRing J.subgroup ι (levelHeckeCombination J R s c) =
      levelHeckeCombination J ℂ s c := by
    unfold levelHeckeCombination
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [changeCoefficientRing_smul, changeCoefficientRing_doubleCoset]
    simpa only [RingHom.comp_apply] using congrArg (fun φ : K →+* ℂ =>
      φ (c g) • (doubleCoset J g : LevelHeckeAlgebra ℂ J.subgroup)) hι
  have hl : changeCoefficientRing J.subgroup ι (splitLocalHeckeElement (R := R) hsplit f) =
      splitLocalHeckeElement (R := ℂ) hsplit f := by
    apply Subtype.ext
    apply Finsupp.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      change ι ((splitLocalHeckeElement (R := R) hsplit f).val (g : _)) =
        (splitLocalHeckeElement (R := ℂ) hsplit f).val (g : _)
      exact (splitLocalTest_eq_splitLocalHeckeElement hsplit ι f g).symm.trans
        (splitLocalTest_eq_splitLocalHeckeElement hsplit (RingHom.id ℂ) f g)
  rw [ordinaryLevelHeckeElement, map_mul, hh, hl]
  rfl

private theorem trace_quotientDirectSumHeckeLocalOperator_eq_single
    {Z : Type*} {M : Z → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    {p : ∀ a, Submodule ℂ (M a)}
    (σ : ∀ a, Representation ℂ τ.FiniteAdelicPoints (M a ⧸ p a))
    (a₀ : Z) (hB : ∀ a, a ≠ a₀ → Subsingleton (M a ⧸ p a)) :
    LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hsplit s c f σ) =
      LinearMap.trace ℂ _ (heckeLocalOperator hsplit (σ a₀) s c f) := by
  let := quotientDirectSumAddCommGroup p
  let e := directSumSingleEquiv (R := ℂ) (β := fun a => M a ⧸ p a) a₀ hB
  let eσ : (σ a₀).Equiv (Representation.directSum σ) := Representation.Equiv.mk e fun g =>
    LinearMap.ext fun v => (DirectSum.lmap_lof (fun a => σ a g) a₀ v).symm
  exact trace_heckeLocalOperator_of_equiv (instW := quotientDirectSumAddCommGroup p) hsplit s c f eσ

end FiniteTest

section CharacterTrace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [_root_.Algebra.IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)
  (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)

local notation "τ" => D.rationalInvolution
local notation "Gf" => (τ).FiniteAdelicPoints
local notation "J" => inverseOpposite U.obj
local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "ha" => D.positiveRealScalarStabilizer_ad C
local notation "α" => D.kottwitzPositiveScalarCharacter χ
local notation "Wα" => D.coefficientCharacterVectors C z α⁻¹ ρ
local notation "κξ" => D.coefficientCharacterKAction C z α⁻¹ hz ρ
local notation "δξ" => D.coefficientCharacterLieAction C z α⁻¹ ha ρ
local notation "Aα" => D.automorphicCharacterForms C z α
local notation "κA" => D.automorphicCharacterKAction C z α hz
local notation "δA" => D.automorphicCharacterLieAction C z α ha
local notation "πA" => D.automorphicCharacterFiniteAction C z α
local notation "ALevel" => fixedVectors (R := ℂ) (V := Aα) πA (J).subgroup
local notation "κLevel" => D.automorphicCharacterLevelKAction C z α hz (J).subgroup
local notation "δLevel" => D.automorphicCharacterLevelLieAction C z α ha (J).subgroup
local notation "commK" => D.automorphicCharacterFiniteAction_commute_k C z α hz
local notation "commL" => D.automorphicCharacterFiniteAction_commute_lie C z α ha
local notation "σ(" i ")" => fun a : positiveRealScalars →* ℂˣ =>
  D.automorphicCharacterCohomologyAction C z a hz ha ρ i

private local instance : AddCommGroup ALevel := @Submodule.addCommGroup ℂ Aα _ _ _ (ALevel)
private local instance : Module ℂ ALevel := @Submodule.module ℂ Aα _ _ _ (ALevel)

variable {p₀ : ℕ} [Fact p₀.Prime]
  {Lp : Subgroup (D.rationalInvolution.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀)}
  (hsplit : (inverseOpposite U.obj).subgroup.map (D.rationalInvolution.finiteAdelicPointsSplit p₀
      (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
    (Lp.comap (D.rationalInvolution.dividingLocalMap p₀
      ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
  (s : Finset D.rationalInvolution.FiniteAdelicPoints) (c : D.rationalInvolution.FiniteAdelicPoints → K)
  (f : LevelHeckeAlgebra ℚ Lp)

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite K W] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private theorem trace_quotientDirectSumHeckeLocalOperator_eq_character
    (hχ : HasCentralCharacter τ (D.coefficientRepresentation ρ) χ) (i : ℕ) :
    LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hsplit s c f σ(i)) =
      LinearMap.trace ℂ _ (heckeLocalOperator hsplit (σ(i) α) s c f) := by
  have hα : α = (scalarCharacter D χ)⁻¹ := by
    apply MonoidHom.ext
    intro a
    simp only [D.kottwitzPositiveScalarCharacter_apply, MonoidHom.inv_apply, scalarCharacter_apply]
  exact trace_quotientDirectSumHeckeLocalOperator_eq_single hsplit s c f σ(i) α fun a h =>
    automorphicCharacterCohomology_subsingleton D C ρ hχ i a (hα ▸ h)

omit [IsCMField F] [Module.Finite ℚ A] in
private theorem isSmooth_characterFiniteAction (c : positiveRealScalars →* ℂˣ) :
    IsSmooth (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) c)
      (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) c) := by
  cases n
  · exact (Nat.not_lt_zero 1 D.rank_gt_one).elim
  · exact isSmooth_cmHarrisAutomorphicCharacterFiniteAction D C c

omit [IsCMField F] in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1250000 in
/-- The single positive-scalar character contributes the trace on fixed-level relative cohomology. -/
theorem trace_quotientDirectSumHeckeLocalOperator_eq_ordinaryLevel
    {R : Type} [Field R] [CharZero R] [Algebra K R]
    (ι : R →+* ℂ) (hι : ι.comp (algebraMap K R) = algebraMap K ℂ)
    (hχ : HasCentralCharacter τ (D.coefficientRepresentation ρ) χ) (i : ℕ) :
    LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hsplit s c f σ(i)) =
      LinearMap.trace ℂ _ ((D.archimedeanPair C).cohomologyMap
        (tensorRightCoefficientIntertwiners (V := ALevel) (W := ALevel)
          (ρV := κLevel) (πV := δLevel) (ρW := κLevel) (πW := δLevel) κξ δξ
          (cmHarrisAutomorphicLevelHecke D C U χ ι (ordinaryLevelHeckeElement hsplit s c f R))) i) := by
  have h₀ := trace_quotientDirectSumHeckeLocalOperator_eq_character D C ρ U χ hsplit s c f hχ i
  let t := ordinaryLevelHeckeElement hsplit s c f ℂ
  let t' := changeCoefficientRing (J).subgroup ι (ordinaryLevelHeckeElement hsplit s c f R)
  have ht : t' = t := changeCoefficientRing_ordinaryLevelHeckeElement hsplit s c f ι hι
  let S := σ(i) α
  have hop : heckeLocalOperator hsplit S s c f = heckeAct S (J).subgroup (J).subgroup t :=
    heckeAct_comp_splitLocalHeckeAction hsplit S (levelHeckeCombination J ℂ s c) f
  let : Module.Finite ℂ D.complexLieAlgebra := D.finite_complexLieAlgebra
  let : Module.Finite ℂ (ℂ ⊗[K] W) := inferInstance
  let : Module.Finite ℂ Wα := Module.Finite.of_injective
    (Wα).subtype Subtype.val_injective
  have hs : IsSmooth (V := Aα) πA := isSmooth_characterFiniteAction D C α
  let op : coefficientIntertwiners κLevel δLevel κLevel δLevel :=
    fixedLevelHeckeCoefficient (V := Aα) (σG := πA) κA δA commK commL J t'
  have hop' : op = cmHarrisAutomorphicLevelHecke D C U χ ι (ordinaryLevelHeckeElement hsplit s c f R) :=
    Subtype.ext rfl
  let tr (a : coefficientIntertwiners κLevel δLevel κLevel δLevel) : ℂ :=
    LinearMap.trace ℂ _ ((D.archimedeanPair C).cohomologyMap
      (tensorRightCoefficientIntertwiners (V := ALevel) (W := ALevel)
        (ρV := κLevel) (πV := δLevel) (ρW := κLevel) (πW := δLevel) κξ δξ a) i)
  have hraw :=
    @trace_heckeAct_fixed_tensorCohomology Gf (D.archimedeanCentralizer C) D.complexLieAlgebra Aα Wα
      _ _ _ _ _ _ _ _ _ _ πA κA δA commK commL J (D.archimedeanPair C) κξ δξ i _ _ hs t'
  have h₁ : LinearMap.trace ℂ _ (heckeAct S (J).subgroup (J).subgroup t') = tr op := hraw
  let M := (D.archimedeanPair C).tensorCohomology (V := Aα) (W := Wα) κA δA κξ δξ i
  let trFixed := LinearMap.trace ℂ (fixedVectors (V := M) S (J).subgroup)
  let action := heckeAct (V := M) S (J).subgroup (J).subgroup
  have h₂ := congrArg trFixed hop
  have h₃ := congrArg (fun u : LevelHeckeAlgebra ℂ (J).subgroup => trFixed (action u)) ht.symm
  have h₄ := congrArg tr hop'
  exact h₀.trans (h₂.trans (h₃.trans (h₁.trans h₄)))

end CharacterTrace

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
