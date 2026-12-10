import Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesProof
import Langlands.Shimura.PEL.HarrisKottwitzFiniteAdelicConjugacy

/-! # Rational representatives for prescribed local unitary classes -/

noncomputable section

open NumberField Filter
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open CentralSimple GroupScheme.Quaternionic GroupScheme.SU3Root TraceFormula
open Global (FiniteAdeles FiniteCompletion Place placeCompletion)
open Global.FiniteAlgebraAdelicCoordinates

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "s" => D.rationalInvolution
local notation "sE" => D.involution
local notation "Af" => FiniteAdeles ℚ
local notation "AE" => FiniteAdeles E
local notation "e" => finiteAdelicScalarEquiv (E := E) (A := A)
local notation "sR" => (s).baseChange ℝ
local notation "sAf" => (s).baseChange Af
local notation "g" => (s).underlyingUnit
local notation "atReal" => (s).diagonalPoints ℝ
local notation "atFinite" => (s).finiteAdelicDiagonal

/-- Project the underlying finite adelic unit from rational coefficients to the
tensor algebra at a finite place of the totally real field. -/
def finiteCompletionUnit (v : Global.FinitePlace E) :
    (Af ⊗[ℚ] A)ˣ →* (FiniteCompletion E v ⊗[E] A)ˣ :=
  Units.map ((evalTensor v).toRingHom.comp (e).toRingHom).toMonoidHom

private theorem scalar_mul_eq_reverse {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    {a b : Bˣ} {c : Rˣ} (h : a * b = AlgebraInvolution.scalarUnits c) :
    b * a = AlgebraInvolution.scalarUnits c := by
  rw [eq_inv_mul_of_mul_eq h, mul_assoc, (AlgebraInvolution.scalarUnits_commute c a).eq,
    ← mul_assoc, inv_mul_cancel, one_mul]

private theorem unit_adjoint_mul {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (τ : AlgebraInvolution R B) (z : τ.similitudes) :
    τ (τ.underlyingUnit z : B) * (τ.underlyingUnit z : B) =
      algebraMap R B (τ.multiplier z : R) :=
  congrArg Units.val (scalar_mul_eq_reverse ((τ.mem_similitudes_iff_units z.val).mp z.property))

private def representativeInvolution : FirstKindInvolution E A :=
  ⟨(sE).linear, (sE).map_one, (sE).map_mul, (sE).involutive⟩

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem representativeInvolution_onCenter (z : F) :
    D.representativeInvolution (algebraMap F A z) = algebraMap F A (conjugation E F z) := by
  change (sE) (algebraMap F A z) = _
  rw [D.onCenter, conjugation_unique E F _ (cmConjugation_ne_one E F)]

omit [IsTotallyReal E] in
private theorem finiteScalarEquiv_tmul (r : Af) (a : A) :
    e (r ⊗ₜ[ℚ] a) =
      Global.AdelicFunctoriality.finiteAdeleTensorEquiv ℚ E (r ⊗ₜ[ℚ] (1 : E)) ⊗ₜ[E] a := by
  rfl

omit [IsTotallyReal E] in
@[simp] theorem finiteCompletionUnit_extendUnit (v : Global.FinitePlace E) (a : Aˣ) :
    finiteCompletionUnit v (extendUnit Af a) = extendUnit (FiniteCompletion E v) a := by
  apply Units.ext
  change evalTensor v (e ((1 : Af) ⊗ₜ[ℚ] (a : A))) =
    (1 : FiniteCompletion E v) ⊗ₜ[E] (a : A)
  rw [finiteScalarEquiv_tmul, ← Algebra.TensorProduct.one_def, map_one]
  change eval v (1 : AE) ⊗ₜ[E] (a : A) = _
  rw [map_one]

omit [IsScalarTower E F A] in
/-- The change from rational to totally real finite adelic coefficients
intertwines the two scalar-extended involutions. -/
theorem finiteAdelicScalarEquiv_map_involution (a : Af ⊗[ℚ] A) :
    e ((sAf) a) = (sE).baseChange AE (e a) := by
  induction a using TensorProduct.inductionOn with
  | tmul r a =>
      rw [AlgebraInvolution.baseChange_tmul, finiteScalarEquiv_tmul, finiteScalarEquiv_tmul,
        AlgebraInvolution.baseChange_tmul]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem realCompletion_adjoint_mul {γ : (s).similitudes} {x : (s).Points ℝ}
    (hx : AlgebraInvolution.Points.multiplier s ℝ (atReal γ) =
      AlgebraInvolution.Points.multiplier s ℝ x) (v : InfinitePlace E) :
    let b := D.realCompletionUnit v ((sR).underlyingUnit x)
    D.representativeInvolution.baseChange v.Completion (b : v.Completion ⊗[E] A) * b =
      algebraMap E (v.Completion ⊗[E] A) (algebraMap ℚ E ((s).multiplier γ : ℚ)) := by
  let project : (s).Points ℝ →* (v.Completion ⊗[E] A)ˣ :=
    (D.realCompletionUnit v).comp (sR).underlyingUnit
  let b := project (x * (atReal γ)⁻¹)
  have hkernel : x * (atReal γ)⁻¹ ∈ (AlgebraInvolution.Points.multiplier s ℝ).ker := by
    change AlgebraInvolution.Points.multiplier s ℝ (x * (atReal γ)⁻¹) = 1
    rw [map_mul, map_inv, hx, mul_inv_cancel]
  have hb : b ∈ ((sE).baseChange v.Completion).unitary :=
    (D.realCompletionUnit_mem_unitary_iff _).mp
      ((sR).unitaryEquivKernel.symm ⟨x * (atReal γ)⁻¹, hkernel⟩).property v
  have hbUnit : ((sE).baseChange v.Completion).units b * b = 1 := by
    simpa only [map_one] using scalar_mul_eq_reverse (c := (1 : v.Completionˣ))
      (Units.ext (((sE).baseChange v.Completion).mem_unitary_iff b |>.mp hb))
  have hb1 : ((sE).baseChange v.Completion) (b : v.Completion ⊗[E] A) * b = 1 :=
    congrArg Units.val hbUnit
  have he : project x = b * extendUnit v.Completion (g γ) := by
    change project x = project (x * (atReal γ)⁻¹) * extendUnit v.Completion (g γ)
    rw [show extendUnit v.Completion (g γ) = project (atReal γ) from
      (D.realCompletionUnit_diagonal v γ).symm, ← map_mul, inv_mul_cancel_right]
  change ((sE).baseChange v.Completion) (project x : v.Completion ⊗[E] A) * project x = _
  rw [he, Units.val_mul, AlgebraInvolution.apply_mul, mul_assoc,
    ← mul_assoc (((sE).baseChange v.Completion) (b : v.Completion ⊗[E] A)), hb1, one_mul]
  change ((1 : v.Completion) ⊗ₜ[E] (s) (g γ : A)) * ((1 : v.Completion) ⊗ₜ[E] (g γ : A)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, unit_adjoint_mul s γ,
    IsScalarTower.algebraMap_apply ℚ E A]
  exact (Algebra.TensorProduct.includeRight : A →ₐ[E] v.Completion ⊗[E] A).commutes _

omit [IsScalarTower E F A] in
private theorem finiteCompletion_adjoint_mul {γ : (s).similitudes} {y : (s).FiniteAdelicPoints}
    (hy : AlgebraInvolution.Points.multiplier s Af (atFinite γ) =
      AlgebraInvolution.Points.multiplier s Af y) (v : Global.FinitePlace E) :
    let b := finiteCompletionUnit v ((sAf).underlyingUnit y)
    D.representativeInvolution.baseChange (FiniteCompletion E v)
      (b : FiniteCompletion E v ⊗[E] A) * b =
      algebraMap E (FiniteCompletion E v ⊗[E] A) (algebraMap ℚ E ((s).multiplier γ : ℚ)) := by
  let a := (sAf).underlyingUnit y
  have h : (sAf) (a : Af ⊗[ℚ] A) * a = algebraMap ℚ (Af ⊗[ℚ] A) ((s).multiplier γ : ℚ) := by
    have hν := congrArg Units.val hy
    change algebraMap ℚ Af ((s).multiplier γ : ℚ) = ((sAf).multiplier y : Af) at hν
    rw [IsScalarTower.algebraMap_apply ℚ Af (Af ⊗[ℚ] A), hν]
    exact unit_adjoint_mul sAf y
  let f := (evalTensor v).toRingHom.comp (e).toRingHom
  have hfσ : f ((sAf) (a : Af ⊗[ℚ] A)) =
      ((sE).baseChange (FiniteCompletion E v)) (f (a : Af ⊗[ℚ] A)) := by
    change evalTensor v (e ((sAf) (a : Af ⊗[ℚ] A))) =
      ((sE).baseChange (FiniteCompletion E v)) (evalTensor v (e (a : Af ⊗[ℚ] A)))
    rw [D.finiteAdelicScalarEquiv_map_involution]
    exact (sE).changeCoefficients_involution (eval v) (e (a : Af ⊗[ℚ] A))
  change ((sE).baseChange (FiniteCompletion E v)) (f (a : Af ⊗[ℚ] A)) * f (a : Af ⊗[ℚ] A) = _
  rw [← hfσ, ← map_mul, h, ← IsScalarTower.algebraMap_apply ℚ E (FiniteCompletion E v ⊗[E] A)]
  exact f.map_rat_algebraMap _

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Given the ambient local conjugacies and cofinite finite unitary conjugacy,
one rational similitude realizes the real class and all prescribed finite
local unitary classes. Its underlying unit is rationally conjugate to the
original underlying unit. -/
theorem exists_rationalRepresentative_of_localUnitaryClasses
    (hD : D.IsDivision) (γ : (s).similitudes) (x : (s).Points ℝ) (y : (s).FiniteAdelicPoints)
    (hx : AlgebraInvolution.Points.multiplier s ℝ (atReal γ) =
      AlgebraInvolution.Points.multiplier s ℝ x)
    (hy : AlgebraInvolution.Points.multiplier s Af (atFinite γ) =
      AlgebraInvolution.Points.multiplier s Af y)
    (hreal : ∀ v : InfinitePlace E, IsConj (extendUnit v.Completion (g γ))
      (D.realCompletionUnit v ((sR).underlyingUnit x)))
    (hfinite : ∀ v : Global.FinitePlace E, IsConj (extendUnit (FiniteCompletion E v) (g γ))
      (finiteCompletionUnit v ((sAf).underlyingUnit y)))
    (hcofinite : ∀ᶠ v : Global.FinitePlace E in cofinite,
      IsTwistedConjugate ((sE).baseChange (FiniteCompletion E v)).unitary (MonoidHom.id _)
        (extendUnit (FiniteCompletion E v) (g γ))
        (finiteCompletionUnit v ((sAf).underlyingUnit y))) :
    ∃ η : (s).similitudes, (s).multiplier η = (s).multiplier γ ∧
      (∃ d : Aˣ, g η = d⁻¹ * g γ * d) ∧ IsConj (atReal η) x ∧
      ∀ v : Global.FinitePlace E,
        IsTwistedConjugate ((sE).baseChange (FiniteCompletion E v)).unitary (MonoidHom.id _)
          (extendUnit (FiniteCompletion E v) (g η))
          (finiteCompletionUnit v ((sAf).underlyingUnit y)) := by
  let : DivisionRing A := D.divisionRingOfIsDivision hD
  let : FiniteDimensional F A := D.finite
  let : Algebra.IsCentral F A := D.central
  let c := (s).multiplier γ
  let cE := algebraMap ℚ E (c : ℚ)
  have hγ : D.representativeInvolution (g γ : A) * (g γ : A) = algebraMap E A cE := by
    change (s) (g γ : A) * (g γ : A) = algebraMap E A (algebraMap ℚ E (c : ℚ))
    rw [← IsScalarTower.algebraMap_apply ℚ E A]
    exact unit_adjoint_mul s γ
  let δ : ∀ v : Place E, (placeCompletion E v ⊗[E] A)ˣ
    | .inl v => D.realCompletionUnit v ((sR).underlyingUnit x)
    | .inr v => finiteCompletionUnit v ((sAf).underlyingUnit y)
  have hδ (v : Place E) :
      D.representativeInvolution.baseChange (placeCompletion E v)
        (δ v : placeCompletion E v ⊗[E] A) * δ v =
        algebraMap E (placeCompletion E v ⊗[E] A) cE := by
    cases v with
    | inl v => exact D.realCompletion_adjoint_mul hx v
    | inr v => exact D.finiteCompletion_adjoint_mul hy v
  have hambient (v : Place E) : IsConj (extendUnit (placeCompletion E v) (g γ)) (δ v) := by
    cases v with
    | inl v => exact hreal v
    | inr v => exact hfinite v
  have hunitary : ∀ᶠ v : Global.FinitePlace E in cofinite,
      ∃ u ∈ UnitaryPoints.unitaryPoints D.representativeInvolution (placeCompletion E (.inr v)),
        (δ (.inr v) : placeCompletion E (.inr v) ⊗[E] A) =
          (u⁻¹ : (placeCompletion E (.inr v) ⊗[E] A)ˣ) *
            ((1 : placeCompletion E (.inr v)) ⊗ₜ[E] (g γ : A)) * u := by
    filter_upwards [hcofinite] with v hv
    obtain ⟨u, hu, he⟩ := hv
    refine ⟨u, (((sE).baseChange (FiniteCompletion E v)).mem_unitary_iff u).mp hu, ?_⟩
    exact (congrArg Units.val he).symm
  obtain ⟨d, hd, hl⟩ := numberFieldUnitaryConjugateRepresentatives E F A
    D.representativeInvolution D.representativeInvolution_onCenter (g γ) cE hγ δ hδ
    (fun v => by
      obtain ⟨a, ha⟩ := isConj_iff.mp (hambient v)
      refine ⟨a⁻¹, ?_⟩
      rw [inv_inv]
      exact (congrArg Units.val ha).symm)
    hunitary
  let b := d⁻¹ * g γ * d
  have hb : (s).units b * b = AlgebraInvolution.scalarUnits c := by
    apply Units.ext
    change (s) (b : A) * (b : A) = algebraMap ℚ A (c : ℚ)
    rw [IsScalarTower.algebraMap_apply ℚ E A]
    exact hd
  let η : (s).similitudes :=
    ⟨(b, c), ((s).mem_similitudes_iff_units (b, c)).mpr (scalar_mul_eq_reverse hb)⟩
  have hloc (v : Place E) :
      IsTwistedConjugate ((sE).baseChange (placeCompletion E v)).unitary (MonoidHom.id _)
        (extendUnit (placeCompletion E v) (g η)) (δ v) := by
    obtain ⟨u, hu, he⟩ := hl v
    exact ⟨u, (((sE).baseChange (placeCompletion E v)).mem_unitary_iff u).mpr hu,
      Units.ext he.symm⟩
  refine ⟨η, rfl, ⟨d, rfl⟩, D.isConj_of_realCompletionUnit_conj ?_ ?_, fun v => hloc (.inr v)⟩
  · exact hx
  · intro v
    rw [D.realCompletionUnit_diagonal]
    exact hloc (.inl v)

end Langlands.Shimura.CentralSimpleUnitaryData
