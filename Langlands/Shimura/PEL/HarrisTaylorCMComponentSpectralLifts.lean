import Langlands.Shimura.PEL.HarrisTaylorCMComponentSmoothGluing
import Langlands.Shimura.PEL.HarrisTaylorCMCochainFormsInjectivity
import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaInclusions
import Langlands.Shimura.Unitary.HarrisUnitaryRelativeCohomology
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.Archimedean.RelativeCohomologyRestrictionNaturality

/-! # Lifting compact spectral summands to fixed-character automorphic forms -/

noncomputable section

open NumberField _root_.Algebra MeasureTheory
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.QuotientIntegration Langlands.FiniteVectors

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 2000] quotientBorel

local instance nestedAddCommGroup {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : Submodule ℂ V) (N : Submodule ℂ M) : AddCommGroup N :=
  Submodule.addCommGroup N

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (χ : positiveRealScalars →* ℂˣ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "K∞" => D.archimedeanCentralizer C
local notation "Kc" => harrisUnitaryCompact n I d
local notation "κ" => (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom.comp
  (harrisUnitaryCompactInclusion n I d)
local notation "inc" => (D.complexLieChartEquiv C).symm.toLieHom.comp
  (harrisUnitaryLieInclusion n I)

private local instance : Fintype I := Fintype.ofFinite I

private local instance : AddCommGroup (D.automorphicCharacterForms C z χ) :=
  Submodule.addCommGroup _

private local instance : AddCommGroup (D.rationalCharacterFunctions C z χ) :=
  Submodule.addCommGroup _

local notation "Forms(" H ")" => fixedVectors (R := ℂ)
  (V := D.automorphicCharacterForms C z χ) (D.automorphicCharacterFiniteAction C z χ) H
local notation "Smooth(" H ")" => CMHarrisSmoothLevel D C χ H

private local instance (H : Subgroup Gf) : AddCommGroup (Forms(H)) :=
  Submodule.addCommGroup _

private local instance (H : Subgroup Gf) : AddCommGroup (Smooth(H)) :=
  Submodule.addCommGroup _

local notation "ρf(" H ")" => D.automorphicCharacterLevelKAction C z χ hz H
local notation "πf(" H ")" => D.automorphicCharacterLevelLieAction C z χ had H
local notation "ρs(" H ")" => cmHarrisSmoothLevelKAction D C χ H
local notation "πs(" H ")" => cmHarrisSmoothLevelLieAction D C χ H

/-- Inclusion of the fixed-character automorphic forms at a finite level into the
smooth fixed-character functions at that level. -/
abbrev cmHarrisFormsToSmoothLevel (H : Subgroup Gf) :
    coefficientIntertwiners (V := Forms(H)) (W := Smooth(H)) (ρf(H)) (πf(H)) (ρs(H)) (πs(H)) :=
  fixedLevelIntertwiner (W := D.automorphicCharacterForms C z χ)
    (V := D.rationalCharacterFunctions C z χ) (L := D.complexLieAlgebra)
    (σG := D.automorphicCharacterFiniteAction C z χ)
    (τG := D.rationalCharacterFiniteAction C z χ)
    (D.automorphicCharacterKAction C z χ hz) (D.automorphicCharacterLieAction C z χ had)
    (D.automorphicCharacterFiniteAction_commute_k C z χ hz)
    (D.automorphicCharacterFiniteAction_commute_lie C z χ had)
    (D.rationalCharacterKAction C z χ hz) (D.rationalCharacterLieAction C z χ had)
    (D.rationalCharacterFiniteAction_commute_k C z χ hz)
    (D.rationalCharacterFiniteAction_commute_lie C z χ had)
    (D.automorphicToRationalCharacter C z χ)
    (D.automorphicToRationalCharacter_finiteAction C z χ)
    (D.automorphicToRationalCharacter_kAction C z χ hz)
    (D.automorphicToRationalCharacter_lieAction C z χ had) H

theorem cmHarrisFormsToSmoothLevel_injective (H : Subgroup Gf) :
    Function.Injective (cmHarrisFormsToSmoothLevel D C χ H).val := by
  intro f g h
  apply Subtype.ext
  exact D.automorphicToRationalCharacter_injective C z χ (congrArg Subtype.val h)

/-- The level inclusion with its actions restricted to the norm-one pair. -/
abbrev cmHarrisFormsToSmoothUnitaryLevel (H : Subgroup Gf) :
    coefficientIntertwiners (V := Forms(H)) (W := Smooth(H))
      ((ρf(H)).comp κ) ((πf(H)).comp inc) ((ρs(H)).comp κ) ((πs(H)).comp inc) :=
  restrictCoefficientIntertwiner (D.actualUnitaryPairInclusion C)
    (cmHarrisFormsToSmoothLevel D C χ H)

variable {U : SmallCMLevel D} (S : CMHarrisCompactComponents D C U)

local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Level" => Smooth(Kf)
local notation "Δ" => fun i : S.index => cmHarrisComponentLattice D C U
  (S.archimedean i) (S.finiteAdelic i)
local notation "ρq" => harrisUnitaryFamilyCompactAction Δ
local notation "πq" => harrisUnitaryFamilyDifferential Δ
local notation "res" => cmHarrisSmoothComponentRestriction D C χ S

/-- Restriction of smooth functions intertwines the norm-one group and Lie actions. -/
def cmHarrisSmoothComponentIntertwiner :
    coefficientIntertwiners (V := Level) ((ρs(Kf)).comp κ) ((πs(Kf)).comp inc) ρq πq :=
  ⟨res, mem_coefficientIntertwiners.mpr ⟨fun k f => funext fun i =>
    cmHarrisSmoothComponentRestriction_compact D C χ S k f i, fun X f =>
    funext fun i => cmHarrisSmoothComponentRestriction_lie D C χ S X f i⟩⟩

private def inverseIntertwiningEquiv {K G V W : Type*} [Group K] [LieRing G] [LieAlgebra ℂ G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρV : Representation ℂ K V) (πV : G →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ρW : Representation ℂ K W) (πW : G →ₗ⁅ℂ⁆ Module.End ℂ W) (e : V ≃ₗ[ℂ] W)
    (hK : ∀ k v, e (ρV k v) = ρW k (e v)) (hL : ∀ X v, e (πV X v) = πW X (e v)) :
    coefficientIntertwiners ρW πW ρV πV :=
  ⟨e.symm.toLinearMap, mem_coefficientIntertwiners.mpr ⟨fun k w => e.injective (by
    change e (e.symm (ρW k w)) = e (ρV k (e.symm w))
    rw [e.apply_symm_apply, hK, e.apply_symm_apply]), fun X w => e.injective (by
    change e (e.symm (πW X w)) = e (πV X (e.symm w))
    rw [e.apply_symm_apply, hL, e.apply_symm_apply])⟩⟩

/-- Gluing from the compact quotients is the inverse norm-one intertwiner. -/
def cmHarrisSmoothComponentGluing [hLevel : Nontrivial Level] :
    coefficientIntertwiners (W := Level) ρq πq ((ρs(Kf)).comp κ) ((πs(Kf)).comp inc) :=
  inverseIntertwiningEquiv ((ρs(Kf)).comp κ) ((πs(Kf)).comp inc) ρq πq
    (cmHarrisSmoothComponentEquiv D C S χ)
    (fun k f => funext (cmHarrisSmoothComponentRestriction_compact D C χ S k f))
    (fun X f => funext (cmHarrisSmoothComponentRestriction_lie D C χ S X f))

@[simp]
theorem cmHarrisSmoothComponentRestriction_gluing [Nontrivial Level]
    (f : ∀ i : S.index, harrisUnitarySmoothQuotient n I d (Δ i)) :
    res ((cmHarrisSmoothComponentGluing D C χ S).val f) = f :=
  (cmHarrisSmoothComponentEquiv D C S χ).apply_symm_apply f

section SquareSum

local notation "Y" => harrisUnitarySquareFamilyFin n I d
local notation "Tq(" i ")" => harrisUnitarySquareSumOperator (Δ i) Y
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)

private def squareSumElement : D.EnvelopingAlgebra :=
  ∑ a, (UniversalEnvelopingAlgebra.ι ℂ
    (inc (HarrisUnitaryLieAlgebra.mk (Y a : M)))) ^ 2

private def levelSquareSum : Module.End ℂ Level :=
  Langlands.Archimedean.envelopingAction (V := Level) (πs(Kf)) (squareSumElement D C)

private theorem levelSquareSum_component (i : S.index) (f : Level) :
    res (levelSquareSum D C χ (U := U) f) i = Tq(i) (res f i) := by
  have hr (a : Fin (Fintype.card (I × Fin n × Fin n × Bool))) (v : Level) :
      res (πs(Kf) (inc (HarrisUnitaryLieAlgebra.mk (Y a : M))) v) i =
        harrisUnitaryRealRightAction (Δ i) (Y a) (res v i) := by
    rw [cmHarrisSmoothComponentRestriction_lie, harrisUnitarySmoothDifferential_real]
  change ((LinearMap.proj i).comp res) (levelSquareSum D C χ (U := U) f) = _
  simp only [levelSquareSum, squareSumElement, harrisUnitarySquareSumOperator,
    map_sum, map_pow, Langlands.Archimedean.envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply,
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a _ => by
    simp only [pow_two, Module.End.mul_apply, LinearMap.comp_apply, LinearMap.proj_apply, hr]

private theorem levelSquareSum_polynomial_component (i : S.index) (p : Polynomial ℂ)
    (f : Level) :
    res (Polynomial.aeval (levelSquareSum D C χ (U := U)) p f) i =
      Polynomial.aeval (Tq(i)) p (res f i) :=
  Langlands.Automorphic.CuspidalAdmissible.aeval_intertwine
    ((LinearMap.proj i).comp res) (levelSquareSum_component D C χ S i) p f

include S in
private theorem finite_levelSquareSum_kernel (p : Polynomial ℂ) (hp : p.Monic) :
    Module.Finite ℂ (LinearMap.ker (Polynomial.aeval (levelSquareSum D C χ (U := U)) p)) := by
  let A₀ := LinearMap.ker (Polynomial.aeval (levelSquareSum D C χ (U := U)) p)
  let B₀ (i : S.index) := LinearMap.ker (Polynomial.aeval (Tq(i)) p)
  let f₀ : A₀ →ₗ[ℂ] ∀ i, B₀ i :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp ((res).comp A₀.subtype)).codRestrict (B₀ i) (by
      intro f
      apply LinearMap.mem_ker.mpr
      change Polynomial.aeval (Tq(i)) p (res f.val i) = 0
      rw [← levelSquareSum_polynomial_component D C χ S, LinearMap.mem_ker.mp f.property,
        map_zero]
      rfl)
  letI : Finite S.index := S.finite_index
  letI (i : S.index) : FiniteDimensional ℂ (B₀ i) :=
    letI := S.compact i
    finiteDimensional_harrisUnitarySmoothQuotient_squareSumKernel (Δ i) Y
      span_harrisUnitarySquareFamily_equivFin p hp
  haveI : IsNoetherian ℂ (∀ i, B₀ i) :=
    (IsNoetherian.iff_fg (K := ℂ) (V := ∀ i, B₀ i)).mpr inferInstance
  refine Module.Finite.of_injective f₀ ?_
  intro f g h
  apply Subtype.ext
  apply cmHarrisSmoothComponentRestriction_injective D C S χ
  funext i
  exact congrArg (fun w : ∀ i, B₀ i => (w i).val) h

private def toAmbient : Level →ₗ[ℂ] D.smoothFunctions :=
  D.rationalToSmooth.comp ((D.rationalCharacterFunctions C z χ).subtype.comp
    (Level : Submodule ℂ (D.rationalCharacterFunctions C z χ)).subtype)

private theorem toAmbient_enveloping (u : D.EnvelopingAlgebra) (f : Level) :
    toAmbient D C χ (Langlands.Archimedean.envelopingAction (V := Level) (πs(Kf)) u f) =
      D.envelopingAction C u (toAmbient D C χ f) :=
  Langlands.Archimedean.envelopingAction_intertwine (X := Level) (V := D.smoothFunctions)
    (πs(Kf)) (D.smoothLie C)
    (toAmbient D C χ (U := U)) (fun _ _ => rfl) u f

private theorem aeval_central_mem_ker {B V : Type*} [Ring B] [Algebra ℂ B]
    [AddCommGroup V] [Module ℂ V] (A : B →ₐ[ℂ] Module.End ℂ V) (t : B)
    (u : Subalgebra.center ℂ B) (p : Polynomial ℂ) (v : V)
    (hv : Polynomial.aeval (A t) p v = 0) : Polynomial.aeval (A t) p (A u.val v) = 0 := by
  have hc : ∀ w, A u.val (A t w) = A t (A u.val w) := by
    intro w
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← _root_.map_mul, ← _root_.map_mul,
      Subalgebra.mem_center_iff.mp u.property t]
  rw [← Langlands.Automorphic.CuspidalAdmissible.aeval_apply_commute hc, hv, map_zero]

include S in
private theorem centerFinite_of_polynomial_kernel (p : Polynomial ℂ) (hp : p.Monic)
    (f : Level) (hf : Polynomial.aeval (levelSquareSum D C χ (U := U)) p f = 0) :
    D.IsCenterFinite C (toAmbient D C χ f) := by
  let N := LinearMap.ker (Polynomial.aeval (levelSquareSum D C χ (U := U)) p)
  let B := toAmbient D C χ (U := U)
  let Aₗ := Langlands.Archimedean.envelopingAction (V := Level) (πs(Kf))
  have : Module.Finite ℂ N := finite_levelSquareSum_kernel D C χ S p hp
  have hspan : orbitSpan (D.centerAction C).toMonoidHom (B f) ≤ N.map B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    have hu : Aₗ u.val f ∈ N :=
      LinearMap.mem_ker.mpr (aeval_central_mem_ker Aₗ (squareSumElement D C) u p f hf)
    exact ⟨Aₗ u.val f, hu, toAmbient_enveloping D C χ u.val f⟩
  exact Submodule.finiteDimensional_of_le hspan

end SquareSum

section Lifting

local notation "R(" i ")" => harrisUnitarySmoothCompactAction n I d (Δ i)
local notation "Π(" i ")" => harrisUnitarySmoothLieAction (Δ i)

/-- A smooth function on a single component glues with value zero on the other components. -/
def cmHarrisSmoothComponentLift [hLevel : Nontrivial Level] (i : S.index) :
    coefficientIntertwiners (W := Level) (R(i)) (Π(i)) ((ρs(Kf)).comp κ) ((πs(Kf)).comp inc) :=
  coefficientIntertwinersComp (harrisUnitaryFamilySingle Δ i)
    (cmHarrisSmoothComponentGluing D C χ S (hLevel := hLevel))

private theorem compact_scalar_factorization (k : K∞) :
    ∃ (k₁ : Kc) (a : positiveRealScalars), κ k₁ * z a = k := by
  let e := D.archimedeanCentralizerChartEquiv C
  let h := e k
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  let k₁ := harrisKInfinityUnitaryProjection n I d hn h
  let r := harrisAbsMultiplierRoot n I d h.val
  let a : positiveRealScalars := ⟨r, Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))⟩
  let a₁ : harrisKInfinity n I d :=
    ⟨harrisSplitCentralScalar n I d r, harrisSplitCentralScalar_mem n I d r⟩
  have hs : e (z a) = a₁ := by
    apply Subtype.ext
    let c := C.realSimilitudesEquiv D.totallyRealBasis
    change c (scalarPoint D.rationalInvolution r) = harrisSplitCentralScalar n I d r
    exact (congrArg c (cmHarrisRealPoint_splitCentralScalar D C r).symm).trans
      (c.apply_symm_apply _)
  have h₁ : e (κ k₁) = harrisUnitaryCompactInclusion n I d k₁ := e.apply_symm_apply _
  refine ⟨k₁, a, e.injective ?_⟩
  calc
    e (κ k₁ * z a) = e (κ k₁) * e (z a) := map_mul e _ _
    _ = harrisUnitaryCompactInclusion n I d k₁ * a₁ := congrArg₂ (· * ·) h₁ hs
    _ = e k := harrisKInfinity_compact_mul_scalar n I d hn h

private theorem levelCompactAction_scalar (a : positiveRealScalars) (v : Level) :
    ρs(Kf) (z a) v = (χ a : ℂ) • v :=
  Subtype.ext (Subtype.ext (v.val.property a))

private theorem finite_of_image_orbit {G K V W : Type*} [Monoid G] [Monoid K]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) (τ : Representation ℂ G W) (B : V →ₗ[ℂ] W)
    (v : V) (hv : IsFiniteVector ρ v)
    (h : ∀ g, ∃ (k : K) (c : ℂ), τ g (B v) = c • B (ρ k v)) :
    IsFiniteVector τ (B v) := by
  have : Module.Finite ℂ (orbitSpan ρ v) := hv
  have hspan : orbitSpan τ (B v) ≤ (orbitSpan ρ v).map B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    obtain ⟨k, c, hc⟩ := h g
    change τ g (B v) ∈ (orbitSpan ρ v).map B
    rw [hc]
    exact ((orbitSpan ρ v).map B).smul_mem c ⟨ρ k v, action_mem_orbitSpan ρ k v, rfl⟩
  exact Submodule.finiteDimensional_of_le hspan

private theorem compactFinite_component_lift [hLevel : Nontrivial Level] (i : S.index)
    (f : harrisUnitarySmoothQuotient n I d (Δ i)) (hf : IsFiniteVector (R(i)) f) :
    IsFiniteVector (D.archimedeanTranslation C)
      (toAmbient D C χ ((cmHarrisSmoothComponentLift D C χ S i).val f)) := by
  let lift := cmHarrisSmoothComponentLift D C χ S i
  let F₀ := toAmbient D C χ (U := U)
  let B := F₀.comp lift.val
  refine finite_of_image_orbit (R(i)) (D.archimedeanTranslation C) B f hf ?_
  intro k
  obtain ⟨k₁, a, rfl⟩ := compact_scalar_factorization D C k
  refine ⟨k₁, (χ a : ℂ), ?_⟩
  let v := lift.val f
  let σ := ρs(Kf)
  have hχ := levelCompactAction_scalar D C χ a v
  have hl : lift.val (R(i) k₁ f) = σ (κ k₁) v :=
    (mem_coefficientIntertwiners.mp lift.property).1 k₁ f
  change F₀ (σ (κ k₁ * z a) v) = (χ a : ℂ) • F₀ (lift.val (R(i) k₁ f))
  calc
    F₀ (σ (κ k₁ * z a) v) = F₀ (σ (κ k₁) (σ (z a) v)) :=
      congrArg (fun T : Module.End ℂ Level => F₀ (T v)) (map_mul σ (κ k₁) (z a))
    _ = F₀ (σ (κ k₁) ((χ a : ℂ) • v)) := congrArg (fun w => F₀ (σ (κ k₁) w)) hχ
    _ = (χ a : ℂ) • F₀ (σ (κ k₁) v) := (F₀.comp (σ (κ k₁))).map_smul (χ a : ℂ) v
    _ = (χ a : ℂ) • F₀ (lift.val (R(i) k₁ f)) :=
      congrArg (fun w => (χ a : ℂ) • F₀ w) hl.symm


private theorem polynomial_kernel_component_lift [Nontrivial Level] (i : S.index)
    (f : harrisUnitarySmoothQuotient n I d (Δ i)) (p : Polynomial ℂ)
    (hf : Polynomial.aeval (harrisUnitarySquareSumOperator (Δ i)
      (harrisUnitarySquareFamilyFin n I d)) p f = 0) :
    Polynomial.aeval (levelSquareSum D C χ (U := U)) p
      ((cmHarrisSmoothComponentLift D C χ S i).val f) = 0 := by
  apply cmHarrisSmoothComponentRestriction_injective D C S χ
  funext j
  rw [levelSquareSum_polynomial_component, map_zero]
  change Polynomial.aeval (harrisUnitarySquareSumOperator (Δ j)
      (harrisUnitarySquareFamilyFin n I d)) p
    (res ((cmHarrisSmoothComponentGluing D C χ S).val
      ((harrisUnitaryFamilySingle Δ i).val f)) j) = 0
  rw [cmHarrisSmoothComponentRestriction_gluing]
  by_cases hj : j = i
  · subst j
    simpa [harrisUnitaryFamilySingle] using hf
  · simp [harrisUnitaryFamilySingle, hj]

private theorem automorphic_component_lift [Nontrivial Level] (i : S.index)
    (f : harrisUnitarySmoothQuotient n I d (Δ i)) (hK : IsFiniteVector (R(i)) f)
    (p : Polynomial ℂ) (hp : p.Monic)
    (hf : Polynomial.aeval (harrisUnitarySquareSumOperator (Δ i)
      (harrisUnitarySquareFamilyFin n I d)) p f = 0) :
    ((cmHarrisSmoothComponentLift D C χ S i).val f).1.1.1 ∈ D.automorphicForms C := by
  let v := (cmHarrisSmoothComponentLift D C χ S i).val f
  refine (D.mem_automorphicForms_iff C v.1.1.1).mpr
    ⟨(toAmbient D C χ v).property, cmHarrisSmoothLevel_rational D C χ v,
      ⟨inverseOpposite U.obj, fun k hk => cmHarrisSmoothLevel_finite D C χ v ⟨k, hk⟩⟩,
      compactFinite_component_lift D C χ S i f hK, ?_⟩
  exact centerFinite_of_polynomial_kernel D C χ S p hp v
    (polynomial_kernel_component_lift D C χ S i f p hf)

private theorem exists_forms_of_automorphic (v : Level) (hv : v.1.1.1 ∈ D.automorphicForms C) :
    ∃ f : Forms(Kf), (cmHarrisFormsToSmoothLevel D C χ Kf).val f = v := by
  let f : D.automorphicForms C := ⟨v.1.1.1, hv⟩
  let fχ : D.automorphicCharacterForms C z χ := ⟨f, fun a => by
    apply D.automorphicToRational_injective C
    rw [map_smul]
    change D.automorphicToRational C (D.automorphicKAction C (z a) f) =
      (χ a : ℂ) • D.automorphicToRational C f
    rw [D.automorphicToRational_automorphicKAction C]
    exact v.1.property a⟩
  let fK : Forms(Kf) := ⟨fχ, fun k => by
    apply (D.automorphicToRationalCharacter_injective C z χ)
    change D.automorphicToRationalCharacter C z χ
      (D.automorphicCharacterFiniteAction C z χ k.val fχ) =
        D.automorphicToRationalCharacter C z χ fχ
    rw [D.automorphicToRationalCharacter_finiteAction C z χ]
    exact v.property k⟩
  exact ⟨fK, Subtype.ext (Subtype.ext (Subtype.ext rfl))⟩

private theorem exists_intertwiner_factor {K G V W X : Type*}
    [Group K] [LieRing G] [LieAlgebra ℂ G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    {ρV : Representation ℂ K V} {πV : G →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ρW : Representation ℂ K W} {πW : G →ₗ⁅ℂ⁆ Module.End ℂ W}
    {ρX : Representation ℂ K X} {πX : G →ₗ⁅ℂ⁆ Module.End ℂ X}
    (Φ : coefficientIntertwiners ρW πW ρX πX) (ψ : coefficientIntertwiners ρV πV ρX πX)
    (hΦ : Function.Injective Φ.val) (h : ∀ x, ψ.val x ∈ LinearMap.range Φ.val) :
    ∃ f : coefficientIntertwiners ρV πV ρW πW, Φ.val.comp f.val = ψ.val := by
  let e := LinearEquiv.ofInjective Φ.val hΦ
  let f₀ := e.symm.toLinearMap.comp (ψ.val.codRestrict (LinearMap.range Φ.val) h)
  have hf (x : V) : Φ.val (f₀ x) = ψ.val x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨ψ.val x, h x⟩)
  obtain ⟨hΦK, hΦL⟩ := mem_coefficientIntertwiners.mp Φ.property
  obtain ⟨hψK, hψL⟩ := mem_coefficientIntertwiners.mp ψ.property
  refine ⟨⟨f₀, mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩, LinearMap.ext hf⟩
  · intro k x
    apply hΦ
    rw [hf, hΦK, hf, hψK]
  · intro Y x
    apply hΦ
    rw [hf, hΦL, hf, hψL]

set_option maxHeartbeats 600000 in
/-- A compact-finite spectral inclusion into one component factors through the actual
automorphic forms. -/
theorem exists_cmHarrisComponentSpectralLift [Nontrivial Level] (i : S.index)
    (H : HarrisUnitaryQuotientL2 n I d (Δ i))
    (T : HarrisUnitaryMatsushimaSummand n I d (Δ i) H (Π(i))) :
    ∃ f : coefficientIntertwiners (W := Forms(Kf)) T.compactAction T.lieAction
      ((ρf(Kf)).comp κ) ((πf(Kf)).comp inc),
      (cmHarrisFormsToSmoothLevel D C χ Kf).val.comp f.val =
        (coefficientIntertwinersComp T.inclusion (cmHarrisSmoothComponentLift D C χ S i)).val := by
  let Φ := cmHarrisFormsToSmoothUnitaryLevel D C χ Kf
  let ψ := coefficientIntertwinersComp T.inclusion (cmHarrisSmoothComponentLift D C χ S i)
  have hΦ : Function.Injective Φ.val := cmHarrisFormsToSmoothLevel_injective D C χ Kf
  refine exists_intertwiner_factor Φ ψ hΦ ?_
  intro x
  letI := S.compact i
  have hπ : IsHarrisUnitarySmoothQuotientDifferential n I d (Δ i) (Π(i)) :=
    isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction
  obtain ⟨p, hp, hx⟩ := T.exists_monic_squareSum (Nat.zero_lt_of_lt C.rank_gt_one) hπ x
  have hK : IsFiniteVector (R(i)) x.val := by
    have hsub := le_of_eq T.space_eq
    exact (hsub x.property).2
  exact exists_forms_of_automorphic D C χ (ψ.val x)
    (automorphic_component_lift D C χ S i x.val hK p hp hx)

end Lifting

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
