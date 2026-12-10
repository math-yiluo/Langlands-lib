import Langlands.LinearAlgebra.SimpleTensorModuleCharacterProof
import Langlands.Representation.Jacquet.SphericalCompressionNonNilpotentProof
import Langlands.Representation.Unramified.StandardHeckeSum
import Langlands.Shimura.Coefficients.IrreducibleAlgebraicFinite
import Langlands.Shimura.LevelHeckeAbsoluteIrreducibility
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientCentre
import Langlands.Shimura.PEL.HarrisTaylorCMAutomorphicInvariantComplements
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicQuotient
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAuxiliaryPrime
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFiniteTest
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzIsolationDegree
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelCohomologyFinite
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFixedCohomologyHecke
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularIsolation
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLevel
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSidesReduction
import Langlands.Shimura.Unitary.KottwitzGeometricChartProof
import Langlands.Shimura.Unitary.KottwitzSplitChartRegularIdentity

/-! # Automorphic isolation with regular support -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical DirectSum TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Global Langlands.GaloisRepresentation
open Langlands.Cohomology (baseChangeRepresentation)
open Langlands.LinearAlgebra Langlands.PositiveTraceForms
open Langlands.Jacquet Langlands.GeneralLinear.Iwasawa Langlands.Unramified
open Langlands.BaseChange Langlands.Conductor
open CompactOpenLevel KottwitzLocal KottwitzReal KottwitzUnramified LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology

section ScalarExtension

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {τ : AlgebraInvolution ℚ A} {p : ℕ} [Fact p.Prime] {J : Subgroup τ.FiniteAdelicPoints}
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
  {Kaway : Subgroup (τ.PrimeToPoints p)}
  (hsplit : J.map (τ.finiteAdelicPointsSplit p
      (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
    (Lp.comap (τ.dividingLocalMap p
      ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {V : Type} [AddCommGroup V] [Module K V]
  (π : Representation K τ.FiniteAdelicPoints V)

private theorem scalar_globalizeRational_baseChange (hπ : IsSmooth π)
    (f : LevelHeckeAlgebra ℚ Lp) (l : K)
    (hl : ∀ v : fixedVectors π J, globalizeRational hsplit K f • v = l • v)
    (v : fixedVectors (baseChangeRepresentation ℂ π) J) :
    globalizeRational hsplit ℂ f • v = algebraMap K ℂ l • v := by
  let e := fixedVectorsBaseChangeEquiv ℂ π hπ J
  obtain ⟨t, rfl⟩ := e.surjective v
  have hop : heckeAct π J J (globalizeRational hsplit K f) = l • LinearMap.id :=
    LinearMap.ext hl
  rw [← changeCoefficientRing_globalizeRational hsplit (R := K) (M := ℂ),
    ← fixedVectorsBaseChangeEquiv_hecke J π hπ, hop, LinearMap.baseChange_smul,
    LinearMap.baseChange_id]
  change e (l • t) = _
  rw [← algebraMap_smul ℂ l t, e.map_smul]

end ScalarExtension

section SuccessorRank

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]

variable {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "τ" => D.rationalInvolution
local notation "Gf" => (τ).FiniteAdelicPoints
local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "ha" => D.positiveRealScalarStabilizer_ad C
local notation "level(" U ")" => (inverseOpposite (U).obj).subgroup
local notation "α(" χ ")" => D.kottwitzPositiveScalarCharacter χ
local notation "Rel(" J "," a "," i ")" => D.automorphicCharacterLevelCohomology C z a hz ha J ρ i
local notation "RelModule(" J "," a "," i ")" =>
  D.automorphicCharacterLevelCohomologyModule C z a hz ha J ρ i
local notation "σ(" i ")" => fun a : positiveRealScalars →* ℂˣ =>
  D.automorphicCharacterCohomologyAction C z a hz ha ρ i

section RelativeCohomology

variable [Algebra K ℂ]

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private theorem subsingleton_level_of_ne_character
    {χ : Subgroup.center ((τ).Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter τ (D.coefficientRepresentation ρ) χ)
    (J : Subgroup Gf) (a : positiveRealScalars →* ℂˣ)
    (haχ : a ≠ (scalarCharacter D χ)⁻¹) (i : ℕ) :
    Subsingleton (Rel(J, a, i)) := by
  let Aχ := D.automorphicCharacterForms C z a
  let : AddCommGroup Aχ := Aχ.addCommGroup
  let : Module ℂ Aχ := Aχ.module
  let V : Submodule ℂ Aχ := fixedVectors (D.automorphicCharacterFiniteAction C z a) J
  let : AddCommGroup V := V.addCommGroup
  let : Module ℂ V := V.module
  let Wχ := D.coefficientCharacterVectors C z a⁻¹ ρ
  let : AddCommGroup Wχ := Wχ.addCommGroup
  let : Module ℂ Wχ := Wχ.module
  have hbot := coefficientCharacterVectors_eq_bot D C ρ hχ a⁻¹ fun h =>
    haχ (MonoidHom.ext fun t => by rw [← h]; exact (inv_inv (a t)).symm)
  have : Subsingleton Wχ := Submodule.subsingleton_iff_eq_bot.mpr hbot
  exact HarishChandraPair.tensorCohomology_subsingleton_of_subsingleton_right
    (V := V) (W := Wχ) (D.archimedeanPair C)
    (D.automorphicCharacterLevelKAction C z a hz J) (D.automorphicCharacterLevelLieAction C z a ha J)
    (D.coefficientCharacterKAction C z a⁻¹ hz ρ) (D.coefficientCharacterLieAction C z a⁻¹ ha ρ) i

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem levelCohomology_isScalarTower (J : Subgroup Gf)
    (a : positiveRealScalars →* ℂˣ) (i : ℕ) :
    letI := RelModule(J, a, i)
    IsScalarTower ℂ (LevelHeckeAlgebra ℂ J) (Rel(J, a, i)) := by
  let := RelModule(J, a, i)
  let Aχ := D.automorphicCharacterForms C z a
  let : AddCommGroup Aχ := Aχ.addCommGroup
  let : Module ℂ Aχ := Aχ.module
  let V : Submodule ℂ Aχ := fixedVectors (D.automorphicCharacterFiniteAction C z a) J
  let : AddCommGroup V := V.addCommGroup
  let : Module ℂ V := V.module
  let Wχ := D.coefficientCharacterVectors C z a⁻¹ ρ
  let : AddCommGroup Wχ := Wχ.addCommGroup
  let : Module ℂ Wχ := Wχ.module
  let h := tensorRight_lsmul_mem_coefficientIntertwiners
    (W := V) (E := Wχ)
    (ρW := D.automorphicCharacterLevelKAction C z a hz J)
    (πW := D.automorphicCharacterLevelLieAction C z a ha J)
    (D.coefficientCharacterKAction C z a⁻¹ hz ρ)
    (D.coefficientCharacterLieAction C z a⁻¹ ha ρ)
    (hecke_mem_coefficientIntertwiners (W := Aχ)
      (σG := D.automorphicCharacterFiniteAction C z a) J
      (D.automorphicCharacterKAction C z a hz) (D.automorphicCharacterLieAction C z a ha)
      (D.automorphicCharacterFiniteAction_commute_k C z a hz)
      (D.automorphicCharacterFiniteAction_commute_lie C z a ha))
  refine IsScalarTower.of_algebraMap_smul fun l v => ?_
  change (D.archimedeanPair C).cohomologyAlgebraAction h i
    (algebraMap ℂ (LevelHeckeAlgebra ℂ J) l) v = l • v
  rw [AlgHom.commutes]
  rfl

omit [IsCMField F] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
private theorem trace_quotientDirectSum_eq_levelAction
    {χ : Subgroup.center ((τ).Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter τ (D.coefficientRepresentation ρ) χ)
    (J : CompactOpenLevel Gf)
    {p : ℕ} [Fact p.Prime] {Lp : Subgroup ((τ).Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
    {Kaway : Subgroup ((τ).PrimeToPoints p)}
    (hs : J.subgroup.map ((τ).finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap ((τ).dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
    (s : Finset Gf) (c : Gf → ℂ) (f : LevelHeckeAlgebra ℚ Lp) (i : ℕ) :
    letI := RelModule(J.subgroup, α(χ), i)
    letI := levelCohomology_isScalarTower D C ρ J.subgroup α(χ) i
    LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator (K₀ := ℂ) hs s c f σ(i)) =
      LinearMap.trace ℂ (Rel(J.subgroup, α(χ), i)) (act (Rel(J.subgroup, α(χ), i))
        (levelHeckeCombination J ℂ s c * globalizeRational hs ℂ f)) := by
  let := RelModule(J.subgroup, α(χ), i)
  let := levelCohomology_isScalarTower D C ρ J.subgroup α(χ) i
  have hα : α(χ) = (scalarCharacter D χ)⁻¹ := by
    apply MonoidHom.ext
    intro a
    simp only [D.kottwitzPositiveScalarCharacter_apply, MonoidHom.inv_apply, scalarCharacter_apply]
  let e := directSumSingleEquiv (R := ℂ) α(χ) fun a h =>
    automorphicCharacterCohomology_subsingleton D C ρ hχ i a (hα ▸ h)
  let eσ : (σ(i) α(χ)).Equiv (Representation.directSum σ(i)) :=
    Representation.Equiv.mk e fun g =>
      LinearMap.ext fun v => (DirectSum.lmap_lof (fun a => σ(i) a g) α(χ) v).symm
  have htr := trace_heckeLocalOperator_of_equiv (instW := quotientDirectSumAddCommGroup _)
    hs s c f eσ
  change LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hs s c f σ(i)) =
    LinearMap.trace ℂ _ (heckeLocalOperator hs (σ(i) α(χ)) s c f) at htr
  refine htr.trans ?_
  let t := levelHeckeCombination J ℂ s c * splitLocalHeckeElement hs f
  have ht : heckeLocalOperator hs (σ(i) α(χ)) s c f =
      heckeAct (σ(i) α(χ)) J.subgroup J.subgroup t :=
    heckeAct_comp_splitLocalHeckeAction hs (σ(i) α(χ))
      (levelHeckeCombination J ℂ s c) f
  have hg : splitLocalHeckeElement hs f = globalizeRational hs ℂ f := by
    have h := globalizeRational_smul hs (permRep ℂ J.subgroup) f (unitElement J.subgroup)
    rw [LevelHeckeAlgebra.smul_def, splitLocalHeckeAction_eq_heckeAct,
      heckeAct_permRep_unitElement, heckeAct_permRep_unitElement] at h
    exact h.symm
  refine (congrArg (LinearMap.trace ℂ _) ht).trans ?_
  let Aχ := D.automorphicCharacterForms C z α(χ)
  let Wχ := D.coefficientCharacterVectors C z α(χ)⁻¹ ρ
  let : Module.Finite ℂ D.complexLieAlgebra := D.finite_complexLieAlgebra
  let : Module.Finite ℂ Wχ := Module.Finite.of_injective Wχ.subtype Subtype.val_injective
  have hsm : IsSmooth (V := Aχ) (D.automorphicCharacterFiniteAction C z α(χ)) :=
    isSmooth_cmHarrisAutomorphicCharacterFiniteAction D C α(χ)
  have hfixed := @trace_heckeAct_fixed_tensorCohomology
    Gf (D.archimedeanCentralizer C) D.complexLieAlgebra Aχ Wχ
    _ _ _ _ _ _ _ _ _ _ (D.automorphicCharacterFiniteAction C z α(χ))
    (D.automorphicCharacterKAction C z α(χ) hz) (D.automorphicCharacterLieAction C z α(χ) ha)
    (D.automorphicCharacterFiniteAction_commute_k C z α(χ) hz)
    (D.automorphicCharacterFiniteAction_commute_lie C z α(χ) ha)
    J (D.archimedeanPair C)
    (D.coefficientCharacterKAction C z α(χ)⁻¹ hz ρ)
    (D.coefficientCharacterLieAction C z α(χ)⁻¹ ha ρ) i _ _ hsm t
  refine hfixed.trans ?_
  exact congrArg (fun u : LevelHeckeAlgebra ℂ J.subgroup =>
    LinearMap.trace ℂ (Rel(J.subgroup, α(χ), i)) (act (Rel(J.subgroup, α(χ), i))
      (levelHeckeCombination J ℂ s c * u))) hg

omit [IsCMField F] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem alternatingTrace_eq_middleLevelTrace
    (hdiv : D.IsDivision) (hr : 3 ≤ r + 1 ∨ ∃ σ, σ ≠ C.distinguished)
    (hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (hreg : AlgebraInvolution.IsRegularHighestWeight (r + 1) ρ)
    {χ : Subgroup.center ((τ).Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter τ (D.coefficientRepresentation ρ) χ)
    (J : CompactOpenLevel Gf)
    {p : ℕ} [Fact p.Prime] {Lp : Subgroup ((τ).Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
    {Kaway : Subgroup ((τ).PrimeToPoints p)}
    (hs : J.subgroup.map ((τ).finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap ((τ).dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
    (s : Finset Gf) (c : Gf → ℂ) (f : LevelHeckeAlgebra ℚ Lp) :
    letI := RelModule(J.subgroup, α(χ), r)
    letI := levelCohomology_isScalarTower D C ρ J.subgroup α(χ) r
    (∑ i : Fin (2 * r + 1), (-1 : ℂ) ^ i.val *
      LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hs s c f σ(i.val))) =
      (-1 : ℂ) ^ r * LinearMap.trace ℂ (Rel(J.subgroup, α(χ), r))
        (act (Rel(J.subgroup, α(χ), r))
          (levelHeckeCombination J ℂ s c * globalizeRational hs ℂ f)) := by
  have hα : α(χ) = (scalarCharacter D χ)⁻¹ := by
    apply MonoidHom.ext
    intro a
    simp only [D.kottwitzPositiveScalarCharacter_apply, MonoidHom.inv_apply, scalarCharacter_apply]
  let tr (i : ℕ) :=
    LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hs s c f σ(i))
  have htrZero (i : ℕ) (hi : i ≠ r) : tr i = 0 := by
    refine (trace_quotientDirectSum_eq_levelAction D C ρ hχ J hs s c f i).trans ?_
    let : Subsingleton (Rel(J.subgroup, α(χ), i)) :=
      hα.symm ▸ subsingleton_automorphicCharacterLevelCohomology_of_ne
        D C ρ hdiv hr hρ hreg hχ J i hi
    let := RelModule(J.subgroup, α(χ), i)
    let := levelCohomology_isScalarTower D C ρ J.subgroup α(χ) i
    have hzero : act (Rel(J.subgroup, α(χ), i))
        (levelHeckeCombination J ℂ s c * globalizeRational hs ℂ f) = 0 :=
      Subsingleton.elim _ _
    exact (congrArg (LinearMap.trace ℂ (Rel(J.subgroup, α(χ), i))) hzero).trans (map_zero _)
  let i₀ : Fin (2 * r + 1) := ⟨r, by omega⟩
  exact (Finset.sum_eq_single i₀
    (f := fun i => (-1 : ℂ) ^ i.val * tr i.val)
    (fun i _ hi => by rw [htrZero i.val (fun he => hi (Fin.ext he)), mul_zero])
    (fun h => (h (Finset.mem_univ i₀)).elim)).trans
      (congrArg ((-1 : ℂ) ^ r * ·) (trace_quotientDirectSum_eq_levelAction D C ρ hχ J hs s c f r))

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite K W] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem exists_injective_cohomological_occurrence
    (J : CompactOpenLevel Gf) {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K Gf V) (b : positiveRealScalars →* ℂˣ) (i : ℕ)
    (hsm : IsSmooth (baseChangeRepresentation ℂ πf))
    (hirr : (baseChangeRepresentation ℂ πf).IsIrreducible)
    (hfix : fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup ≠ ⊥)
    (hocc : Nontrivial (D.automorphicCharacterHeckeMultiplicity C z hz ha J.subgroup πf ρ b i)) :
    letI := RelModule(J.subgroup, b, i)
    ∃ ι : fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
        Rel(J.subgroup, b, i),
      Function.Injective ι := by
  let π := baseChangeRepresentation ℂ πf
  let := RelModule(J.subgroup, b, i)
  let : IsSimpleModule (LevelHeckeAlgebra ℂ J.subgroup) (fixedVectors π J.subgroup) :=
    isSimpleModule_fixedVectors J π hsm hirr hfix
  let : Nontrivial (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
      Rel(J.subgroup, b, i)) := hocc
  obtain ⟨ι, hι⟩ := exists_ne (0 : fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
      Rel(J.subgroup, b, i))
  exact ⟨ι, ι.injective_of_ne_zero hι⟩

end RelativeCohomology

/-- The trace identity for the split tests at a compact open level. -/
private def splitTestTrace
    (j : K →+* ℂ) {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K Gf V) (J : CompactOpenLevel Gf)
    (d : ℕ) (s : ℕ → Finset Gf) (c : ℕ → Gf → ℂ) (S : Finset ℕ) : Prop :=
  letI : Algebra K ℂ := j.toAlgebra
  ∀ m : ℕ, 0 < m → ∀ (p : ℕ) [Fact p.Prime], p ∉ S →
    IsUnramifiedAt (rationalPrimePlace p) F →
    ∀ (cp : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
      (Kaway : Subgroup ((τ).PrimeToPoints p))
      (hs : J.subgroup.map ((τ).finiteAdelicPointsSplit p
          (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
        (cp.level.comap ((τ).dividingLocalMap p
          ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
      (πp : SmoothRep.{0, 0, 0} K
        (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)))
      (πaway : Rep.{0} K ((τ).PrimeToPoints p)),
      Nonempty (πf.Equiv (Representation.tprod
        (πp.representation.comp ((τ).finiteLocalMap (rationalPrimePlace p)).toMonoidHom)
        (πaway.ρ.comp ((MonoidHom.snd _ _).comp
          ((τ).finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom)))) →
      ∀ f : LevelHeckeAlgebra ℚ cp.level,
        (∑ i : Fin (2 * r + 1), (-1 : ℂ) ^ i.val *
          LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hs (s m) (c m) f σ(i.val))) =
          (-1 : ℂ) ^ r * (d : ℂ) * j (KottwitzLocal.sphericalHeckeTrace πp.representation f)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 14000000 in
omit [IsCMField F] [Module.Finite K W] in
private theorem regularSupportIsolation_succ
    (hJac : SphericalCompressionNonNilpotentStatement.{0, 0})
    (hchar : SimpleTensorModuleCharacterStatement.{0, 0, 0, 0})
    (U : SmallCMLevel D) :
    CMHarrisRegularSupportAutomorphicIsolationStatement D C ρ U := by
  unfold CMHarrisRegularSupportAutomorphicIsolationStatement
  intro hdiv hr hρ hreg j V _ _ πf hadm hirr hfix hcoh
  have : IsCMField F := IsCMField.ofCMExtension E F
  have : Module.Finite K W := ρ.finite_of_isIrreducible (AlgebraicClosure K) hρ
  let : Algebra K ℂ := j.toAlgebra
  let Q : CompactOpenLevel Gf := inverseOpposite U.obj
  have hprime := exists_splitGoodPrime_not_mem (E := E) (F := F) (A := A) (n := r + 1)
    D L Q (∅ : Finset ℕ)
  obtain ⟨p, hp, _, _, hsplit, cq, Raway, hprod⟩ := hprime
  let : Fact p.Prime := hp
  have hw : Nonempty (UpperPlace E F p) :=
    KottwitzLocal.nonempty_upperPlace (E := E) (K := F) (p := p) hsplit
  obtain ⟨w⟩ := hw
  have hchart := geometricChartExistence.{0, 0, 0} (E := E) (K := F) (A := A)
    D.toSecondKindInvolution (r + 1) p cq
    (padicAlgClComplexEquiv p).symm.toRingHom
  obtain ⟨chart⟩ := hchart
  have hU := map_level_adelicUpperFactorSplit (r := r) (p := p) cq hsplit w chart
    (K := Q.subgroup) (Kaway := Raway) hprod
  let split := adelicUpperFactorSplit cq hsplit w
  let I := upperPrincipalLevel (r := r) w 1
  let Jaway := awayProjectionLevel split Q
  let P := upperPrincipalRefinedLevel cq hsplit w Q 1
  let H₁ := LevelHeckeAlgebra ℂ I.subgroup
  let H₂ := LevelHeckeAlgebra ℂ Jaway.subgroup
  let H := LevelHeckeAlgebra ℂ P.subgroup
  let U' := smallUpperPrincipalRefinedLevel cq hsplit w U 1 hU
  have hP : inverseOpposite U'.obj = P :=
    inverseOpposite_smallUpperPrincipalRefinedLevel cq hsplit w U 1 hU
  have hPsub := subgroup_upperPrincipalRefinedLevel cq hsplit w Q 1 hU
  have hfixQ : fixedVectors πf Q.subgroup ≠ ⊥ := by
    obtain ⟨v, hv, hvg⟩ := hfix
    exact (Submodule.ne_bot_iff _).mpr
      ⟨v, (Representation.mem_invariants _ _).mpr (fun g => hvg g g.2), hv⟩
  have hfixP : ∃ v : V, v ≠ 0 ∧ ∀ g ∈ P.subgroup, πf g v = v := by
    obtain ⟨v, hv, hvg⟩ := hfix
    exact ⟨v, hv, fun g hg => hvg g (Subgroup.mem_inf.mp (hPsub ▸ hg)).1⟩
  have hfixP' : fixedVectors πf P.subgroup ≠ ⊥ := by
    obtain ⟨v, hv, hvg⟩ := hfixP
    exact (Submodule.ne_bot_iff _).mpr
      ⟨v, (Representation.mem_invariants _ _).mpr (fun g => hvg g g.2), hv⟩
  let π := baseChangeRepresentation ℂ πf
  have hadmC : IsAdmissible π :=
    HeckeFactorization.isAdmissible_extendScalars (k := ℂ) hadm
  have hirrC : π.IsIrreducible :=
    isIrreducible_baseChange_of_absolute Q πf ℂ hadm hirr hfixQ
  have hfixCQ : fixedVectors π Q.subgroup ≠ ⊥ :=
    (fixedVectors_baseChange_ne_bot_iff Q πf hadm.1 ℂ).mpr hfixQ
  have hfixCP : fixedVectors π P.subgroup ≠ ⊥ :=
    (fixedVectors_baseChange_ne_bot_iff P πf hadm.1 ℂ).mpr hfixP'
  let T := fixedVectors π P.subgroup
  let ϖ := (splitPlaceField w.1).canonicalTopologicalData.uniformizerUnit
  have hϖ := uniformizerUnit_isUniformizingElement (splitPlaceField w.1)
  let ν : Fin (r + 1) → ℤ := fun i => -(i.val : ℤ)
  have hν : StrictAnti ν := fun i j hij => neg_lt_neg (Int.ofNat_lt.mpr hij)
  let φ := productTensorHomOfEquiv I.subgroup Jaway.subgroup ℂ split.toMulEquiv
    (map_upperPrincipalRefinedLevel cq hsplit w Q 1)
  let a := normalizedDoubleCoset I (torus ϖ ν)
  have hnn : ¬ IsNilpotent (act T (φ (a ⊗ₜ[ℂ] (1 : H₂)))) :=
    not_isNilpotent_upperPrincipalRefinement (r := r) (p := p) D cq hsplit w U
      hJac hU ϖ hϖ ν hν π hadmC hirrC hfixCQ
  have hρC : IsIrreducibleCoefficient D ρ :=
    ρ.isIrreducible_act_of_algebraicClosure hρ ℂ
  have hcentral := hasCentralCharacter_coefficientRepresentation (n := r + 1) D C ρ hρC
  obtain ⟨χ, hχ⟩ := hcentral
  have hα : α(χ) = (scalarCharacter D χ)⁻¹ := by
    apply MonoidHom.ext
    intro a
    simp only [D.kottwitzPositiveScalarCharacter_apply, MonoidHom.inv_apply, scalarCharacter_apply]
  have hcompact := cmHarrisCompactComponents (n := r + 1) D C U' hdiv
  obtain ⟨atlas⟩ := hcompact
  have hcomp (b : positiveRealScalars →* ℂˣ) :
      D.automorphicCharacterLevelHasInvariantComplements C z hz ha P.subgroup b :=
    (congrArg (fun J : CompactOpenLevel Gf =>
      D.automorphicCharacterLevelHasInvariantComplements C z hz ha J.subgroup b) hP).mp
      (cmHarrisAutomorphicCharacterLevelHasInvariantComplements (U := U') D C b atlas)
  have hocc :=
    D.exists_nontrivial_automorphicCharacterHeckeMultiplicity_of_invariantComplements (n := r + 1) C
      z hz ha P.subgroup πf ρ j r hfixP hcoh hcomp
  obtain ⟨b, hb⟩ := hocc
  have hbα : b = α(χ) := by
    by_contra hbα
    let := RelModule(P.subgroup, b, r)
    let := subsingleton_level_of_ne_character D C ρ hχ P.subgroup b (hα ▸ hbα) r
    exact (not_nontrivial_iff_subsingleton.mpr inferInstance) hb
  subst b
  have buildInjection := exists_injective_cohomological_occurrence
    (E := E) (F := F) (A := A) (r := r) (L := L) (τ₀ := τ₀) (K := K) (W := W)
    D C ρ P (V := V) πf α(χ) r
  have hsmC : IsSmooth (baseChangeRepresentation ℂ πf) := hadmC.1
  have hinj := buildInjection hsmC hirrC hfixCP hb
  obtain ⟨ι, hι⟩ := hinj
  let M := Rel(P.subgroup, α(χ), r)
  let relModule := RelModule(P.subgroup, α(χ), r)
  let relTower := levelCohomology_isScalarTower (r := r) D C ρ P.subgroup α(χ) r
  let finRel : Module.Finite ℂ M :=
    (congrArg (fun J : CompactOpenLevel Gf => Module.Finite ℂ (Rel(J.subgroup, α(χ), r))) hP).mp
      (finite_cmHarrisAutomorphicCharacterLevelCohomology (r := r) D C U' ρ α(χ) hdiv r)
  let finT : Module.Finite ℂ T := hadmC.2 P.openSubgroup
  have buildProjector := @exists_traceProjector_positivePowerTensorSpan H₁ H H₂
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    T M T.addCommGroup T.module (LevelHeckeAlgebra.instModuleFixedVectors (ρ := π) P.subgroup)
    inferInstance finT inferInstance inferInstance relModule relTower finRel hchar φ a
  have withOccurrence := buildProjector ι hι
  have hprojector := withOccurrence hnn
  obtain ⟨x, d, hx, hd, htr⟩ := hprojector
  have hord := LocalFactor.PadicAbelian.uniformizerUnit_ord (splitPlaceField w.1).canonicalTopologicalData
  have hcombinations := exists_regularPowerCombination
    (E := E) (F := F) (A := A) (r := r) (p := p) D cq hsplit w U
    (R := (otherUpperSphericalLevel (r := r) w).prod Raway) hU ϖ hord hϖ ν hν (x := x) hx
  obtain ⟨s, c, hregSupport, hpowers, hx₁⟩ := hcombinations
  refine ⟨p, hp, cq, w.1, upperPrincipalLocalCondition cq hsplit w 1, U', d, s, c, {p},
    ?_, hd, hregSupport, hpowers, ?_⟩
  · exact (congrArg CompactOpenLevel.subgroup hP).trans hPsub
  refine (congrArg (fun J : CompactOpenLevel Gf =>
    splitTestTrace (r := r) D C ρ j πf J d s c {p}) hP).mpr ?_
  intro m hm p₀ _ hp₀ hunr c' Kaway hs πp πaway ⟨ef⟩ f
  have hp₀p : p₀ ≠ p := Finset.notMem_singleton.mp hp₀
  have buildLift := exists_one_tmul_globalizeRational
    (E := E) (F := F) (A := A) (r := r) (p := p) D cq hsplit w U
    (p₀ := p₀) hp₀p c' Kaway
  have hlift := buildLift hs f
  obtain ⟨b, hb⟩ := hlift
  let lK := KottwitzLocal.sphericalHeckeTrace πp.representation f
  have hcomm (a b : LevelHeckeAlgebra (AlgebraicClosure K) c'.level) :
      a * b = b * a :=
    unramifiedChartHeckeCommutative.{0, 0, 0, 0}
      D.toSecondKindInvolution (r + 1) (rationalPrimePlace p₀) hunr c' (AlgebraicClosure K) a b
  have sphericalAction := splitLocalHeckeAction_eq_smul
    (A := A) («τ» := D.rationalInvolution) (p₀ := p₀) (J := P) (Lp := c'.level)
    (Kaway := Kaway) (πf := πf) (πp := πp.representation) (πa := πaway.ρ)
    ef hs (AlgebraicClosure K) hcomm hadm hirr hfixP' f
  have hlocal (v : fixedVectors πf P.subgroup) :
      globalizeRational hs K f • v = lK • v :=
    (globalizeRational_smul («τ» := D.rationalInvolution) (p₀ := p₀)
      (J := P.subgroup) (Kaway := Kaway) hs πf f v).trans (sphericalAction v)
  let l := j lK
  have hscalar (v : T) : φ (1 ⊗ₜ[ℂ] b) • v = l • v :=
    (congrArg (fun u : H => u • v) hb).trans
      (scalar_globalizeRational_baseChange (A := A) («τ» := D.rationalInvolution)
        (p := p₀) (J := P.subgroup) (Lp := c'.level) (Kaway := Kaway) (K := K) (V := V)
        hs πf hadm.1 f lK hlocal v)
  have hPowersAtP := (congrArg (fun J : CompactOpenLevel Gf =>
    ∀ m : ℕ, 0 < m → levelHeckeCombination J ℂ (s m) (c m) =
      levelHeckeCombination J ℂ (s 1) (c 1) ^ m) hP).mp hpowers
  have hpow : levelHeckeCombination P ℂ (s m) (c m) = x ^ m :=
    (hPowersAtP m hm).trans (congrArg (fun u : H => u ^ m) hx₁)
  have hmiddle := alternatingTrace_eq_middleLevelTrace
    (E := E) (F := F) (A := A) (r := r) (L := L) (τ₀ := τ₀) (K := K) (W := W)
    D C ρ hdiv hr hρ hreg hχ P (p := p₀) (Lp := c'.level) (Kaway := Kaway) hs (s m) (c m) f
  refine hmiddle.trans ?_
  refine (congrArg (fun u : LevelHeckeAlgebra ℂ P.subgroup =>
    (-1 : ℂ) ^ r * LinearMap.trace ℂ M (act M u))
      (congrArg₂ (fun u v : H => u * v) hpow hb.symm)).trans ?_
  exact (congrArg ((-1 : ℂ) ^ r * ·) (htr b l hscalar m hm)).trans
    (mul_assoc ((-1 : ℂ) ^ r) (d : ℂ) l).symm

end SuccessorRank

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- A Hecke element on a refined Harris CM level isolates the given automorphic finite
part in trace, with all positive powers supported on regular elements at one prime. -/
theorem cmHarrisRegularSupportAutomorphicIsolation (U : SmallCMLevel D) :
    CMHarrisRegularSupportAutomorphicIsolationStatement D C ρ U := by
  cases n with
  | zero =>
      have h := D.rank_gt_one
      omega
  | succ r =>
      exact regularSupportIsolation_succ (r := r) D C ρ
        sphericalCompressionNonNilpotent simpleTensorModuleCharacter U

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
