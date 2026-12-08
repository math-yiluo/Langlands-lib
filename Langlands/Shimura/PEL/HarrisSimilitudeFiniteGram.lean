import Langlands.Shimura.PEL.HarrisKottwitzFiniteAdelicConjugacy
import Langlands.Shimura.PEL.HarrisFormEven

/-! # Finite adelic Gram factors for the Harris datum -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField Set Filter TensorProduct
open scoped TensorProduct NumberField
open Langlands.Global (FiniteAdeles FiniteCompletion)
open Langlands.Global.FiniteAlgebraAdelicCoordinates
open Langlands.Global.AdelicFunctoriality (finiteAdeleTensorEquiv finiteAdeleTensorEquiv_tmul
  finiteAdeleInclusion)
open scoped Langlands.Global.AdelicFunctoriality.FiniteAdeleExtension

namespace Langlands.Shimura.CentralSimpleUnitaryData

open PEL

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Afℚ" => FiniteAdeles ℚ
local notation "AfE" => FiniteAdeles E
local notation "σ" => D.rationalInvolution
local notation "τ" => D.involution
local notation "VE" => Langlands.Global.FinitePlace E
local notation "Vℚ" => Langlands.Global.FinitePlace ℚ

omit [IsTotallyReal E] in
private theorem scalarEquiv_tmul (r : Afℚ) (a : A) :
    finiteAdelicScalarEquiv (E := E) (r ⊗ₜ[ℚ] a) =
      (finiteAdeleInclusion (K := ℚ) (L := E) r) ⊗ₜ[E] a := by
  change (finiteAdeleTensorEquiv ℚ E (r ⊗ₜ[ℚ] (1 : E))) ⊗ₜ[E] a = _
  rw [finiteAdeleTensorEquiv_tmul, _root_.map_one, mul_one]

omit [IsScalarTower E F A] in
private theorem scalarEquiv_involution (a : Afℚ ⊗[ℚ] A) :
    finiteAdelicScalarEquiv (E := E) ((σ).baseChange Afℚ a) =
      (τ).baseChange AfE (finiteAdelicScalarEquiv (E := E) a) := by
  induction a using TensorProduct.inductionOn with
  | tmul r a =>
    rw [AlgebraInvolution.baseChange_tmul, scalarEquiv_tmul, scalarEquiv_tmul,
      AlgebraInvolution.baseChange_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A family of local rational multipliers equal to one at almost every
finite place, regarded as a unit of the finite adeles of `ℚ`. -/
def finiteAdelicUnitOfCofiniteFamily (c : ∀ p : Vℚ, (FiniteCompletion ℚ p)ˣ)
    (hc : ∀ᶠ p in cofinite, c p = 1) : Afℚˣ where
  val := ⟨fun p => (c p).val, hc.mono fun p hp => by
    change (c p).val ∈ p.adicCompletionIntegers ℚ
    rw [hp, Units.val_one]
    exact (p.adicCompletionIntegers ℚ).one_mem⟩
  inv := ⟨fun p => ((c p)⁻¹).val, hc.mono fun p hp => by
    change ((c p)⁻¹).val ∈ p.adicCompletionIntegers ℚ
    rw [hp, inv_one, Units.val_one]
    exact (p.adicCompletionIntegers ℚ).one_mem⟩
  val_inv := by
    apply RestrictedProduct.ext
    exact fun p => (c p).val_inv
  inv_val := by
    apply RestrictedProduct.ext
    exact fun p => (c p).inv_val

set_option maxHeartbeats 1300000 in
/-- Finite local similitudes to the reference form give a full finite-adelic
similitude when the underlying Harris algebra is a division algebra. -/
theorem exists_harrisFiniteAdelicGram (hD : D.IsDivision) (m : Aˣ)
    (hm : (σ) (m : A) = (m : A))
    (hlocal : ∀ p : Vℚ, let K := FiniteCompletion ℚ p
      ∃ (x : (K ⊗[ℚ] A)ˣ) (c : Kˣ),
        (1 : K) ⊗ₜ[ℚ] (m : A) =
          (x : K ⊗[ℚ] A) * (σ).baseChange K x * algebraMap K (K ⊗[ℚ] A) (c : K)) :
    ∃ (x : (Afℚ ⊗[ℚ] A)ˣ) (c : Afℚˣ),
      (1 : Afℚ) ⊗ₜ[ℚ] (m : A) =
        (x : Afℚ ⊗[ℚ] A) * (σ).baseChange Afℚ x * algebraMap Afℚ (Afℚ ⊗[ℚ] A) (c : Afℚ) := by
  classical
  let := D.divisionRingOfIsDivision hD
  obtain ⟨t, ht⟩ := D.exists_finiteAdelicGram_onCofinite (g := 1) hD m.ne_zero hm (Commute.one_right _)
  let good (v : VE) :=
    let R := FiniteCompletion E v
    let tv := evalTensor v t
    tv * (τ).baseChange R tv = (1 : R) ⊗ₜ[E] (m : A) ∧
      (τ).baseChange R tv * tv = (1 : R) ⊗ₜ[E] (m : A)
  have hgood : ∀ᶠ v in cofinite, good v := ht.mono fun _ hv => hv.2
  let under (v : VE) : Vℚ := v.under (𝓞 ℚ)
  let bad : Set Vℚ := under '' {v | ¬ good v}
  have hb : bad.Finite := (Filter.eventually_cofinite.mp hgood).image under
  have hco : ∀ᶠ (p : Vℚ) in cofinite, p ∉ bad :=
    Filter.eventually_cofinite.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hb)
  choose x₀ c₀ hx₀ using hlocal
  let c (p : Vℚ) : (FiniteCompletion ℚ p)ˣ := if p ∈ bad then c₀ p else 1
  have hc : ∀ᶠ p in cofinite, c p = 1 := hco.mono fun p h => ite_eq_right h
  let cA : Afℚˣ := finiteAdelicUnitOfCofiniteFamily c hc
  let d : AfEˣ := Units.map (finiteAdeleInclusion (K := ℚ) (L := E)).toMonoidHom cA
  let invTensor : AfE ⊗[E] A := (τ).baseChange AfE t *
    ((1 : AfE) ⊗ₜ[E] ((m⁻¹ : Aˣ) : A))
  have hex (v : VE) :
      let R := FiniteCompletion E v
      ∃ x : (R ⊗[E] A)ˣ,
        (1 : R) ⊗ₜ[E] (m : A) =
          (x : R ⊗[E] A) * (τ).baseChange R x *
            algebraMap R (R ⊗[E] A) (eval v (d : AfE)) ∧
        (good v → under v ∉ bad →
          x.val = evalTensor v t ∧ (x⁻¹ : (R ⊗[E] A)ˣ).val = evalTensor v invTensor) := by
    let R := FiniteCompletion E v
    let τR := (τ).baseChange R
    let p := under v
    let f : FiniteCompletion ℚ p →ₐ[ℚ] R :=
      (Langlands.Global.AdelicFunctoriality.FiniteExtension.completionMap p v).toRatAlgHom
    have hd : eval v (d : AfE) = f (c p : FiniteCompletion ℚ p) := rfl
    by_cases hp : p ∈ bad
    · let : IsScalarTower ℚ E R := IsScalarTower.of_algebraMap_eq fun q =>
        ((algebraMap E R).map_rat_algebraMap q).symm
      let e := harrisAlgebraEvaluation (E := E) (A := A) f
      let x : (R ⊗[E] A)ˣ := Units.map e.toMonoidHom (x₀ p)
      refine ⟨x, ?_, fun _ h => (h hp).elim⟩
      have he := congrArg e (hx₀ p)
      change e ((1 : FiniteCompletion ℚ p) ⊗ₜ[ℚ] (m : A)) =
        e ((x₀ p : FiniteCompletion ℚ p ⊗[ℚ] A) *
          (σ).baseChange (FiniteCompletion ℚ p) (x₀ p) *
          ((c₀ p : FiniteCompletion ℚ p) ⊗ₜ[ℚ] (1 : A))) at he
      simp only [e, _root_.map_mul, harrisAlgebraEvaluation_tmul, _root_.map_one,
        harrisAlgebraEvaluation_involution D] at he
      rw [hd, show c p = c₀ p from ite_eq_left hp]
      exact he
    · have hv : good v := by
        by_contra hn
        exact hp (Set.mem_image_of_mem under hn)
      let tv := evalTensor v t
      let mv := Units.map (Algebra.TensorProduct.includeRight : A →ₐ[E] R ⊗[E] A).toMonoidHom m
      have hg₁ : tv * τR tv = mv.val := hv.1
      have hg₂ : τR tv * tv = mv.val := hv.2
      have hunit : IsUnit tv :=
        ((show Commute tv (τR tv) from hg₁.trans hg₂.symm).isUnit_mul_iff.mp
          (hg₁ ▸ mv.isUnit : IsUnit (tv * τR tv))).1
      let x := hunit.unit
      have hx : x.val = tv := hunit.unit_spec
      have hxg : x * τR.units x = mv := Units.ext (by
        change x.val * τR x.val = mv.val
        rw [hx, hg₁])
      have hxinv : x⁻¹ = τR.units x * mv⁻¹ := by rw [← hxg, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      refine ⟨x, ?_, fun _ _ => ⟨hx, ?_⟩⟩
      · rw [hd, show c p = 1 from ite_eq_right hp, Units.val_one, _root_.map_one, _root_.map_one, mul_one]
        exact (congrArg Units.val hxg).symm
      · rw [hxinv, Units.val_mul]
        change τR x.val * (mv⁻¹).val = evalTensor v invTensor
        have hτ : evalTensor v ((τ).baseChange AfE t) = τR (evalTensor v t) :=
          (τ).changeCoefficients_involution (eval v) t
        dsimp only [invTensor]
        rw [hx, _root_.map_mul, hτ]
        rfl
  choose x hx using hex
  have hnotbad : ∀ᶠ (v : VE) in cofinite, under v ∉ bad :=
    (Langlands.Global.AdelicFunctoriality.tendsto_under_cofinite (K := ℚ) (L := E)).eventually hco
  have hval : EventuallyIntegral D.totallyRealBasis (fun v => (x v).val) := by
    filter_upwards [hgood, hnotbad, eventuallyIntegral_evalTensor D.totallyRealBasis t] with v hv hbv hi
    rw [((hx v).2 hv hbv).1]
    exact hi
  have hinv : EventuallyIntegral D.totallyRealBasis (fun v => ((x v)⁻¹).val) := by
    filter_upwards [hgood, hnotbad, eventuallyIntegral_evalTensor D.totallyRealBasis invTensor] with v hv hbv hi
    rw [((hx v).2 hv hbv).2]
    exact hi
  let xA := unitsOfCoordinates D.totallyRealBasis x hval hinv
  have hA : (1 : AfE) ⊗ₜ[E] (m : A) =
      (xA : AfE ⊗[E] A) * (τ).baseChange AfE xA * (d.val ⊗ₜ[E] (1 : A)) := by
    apply ext_evalTensor D.totallyRealBasis
    intro v
    have he : evalTensor v (xA : AfE ⊗[E] A) = (x v).val :=
      congrArg Units.val (unitsOfCoordinates_eval D.totallyRealBasis x hval hinv v)
    have hτ : evalTensor v ((τ).baseChange AfE xA) =
        (τ).baseChange (FiniteCompletion E v) (evalTensor v (xA : AfE ⊗[E] A)) :=
      (τ).changeCoefficients_involution (eval v) xA
    rw [_root_.map_mul, _root_.map_mul, hτ, he]
    exact (hx v).1
  let e := finiteAdelicScalarEquiv (E := E) (A := A)
  let u := Units.map e.symm.toMonoidHom xA
  refine ⟨u, cA, e.injective ?_⟩
  have hux : e (u : Afℚ ⊗[ℚ] A) = xA.val := e.apply_symm_apply xA.val
  change e ((1 : Afℚ) ⊗ₜ[ℚ] (m : A)) =
    e ((u : Afℚ ⊗[ℚ] A) * (σ).baseChange Afℚ u * (cA.val ⊗ₜ[ℚ] (1 : A)))
  rw [_root_.map_mul, _root_.map_mul, scalarEquiv_involution D, hux, scalarEquiv_tmul,
    scalarEquiv_tmul, _root_.map_one]
  exact hA

end Langlands.Shimura.CentralSimpleUnitaryData
