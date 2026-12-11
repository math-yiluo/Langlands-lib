import Langlands.Shimura.PEL.HarrisKottwitzRationalAdelicRepresentative

/-! # Finite adelic transport by local unitary conjugators -/

noncomputable section

open NumberField (IsTotallyReal IsTotallyComplex)
open Filter
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open TraceFormula
open Global (FiniteAdeles FiniteCompletion FinitePlace)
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
local notation "sAf" => (s).baseChange Af
local notation "e" => finiteAdelicScalarEquiv (E := E) (A := A)
local notation "pUnit" v:max x:max => finiteCompletionUnit v ((sAf).underlyingUnit x)

private def HasIntegralUnitaryConjugatorAt (x y : (s).FiniteAdelicPoints) (v : FinitePlace E) :
    Prop :=
  let R := FiniteCompletion E v
  let b := D.totallyRealBasis.baseChange R
  ∃ u : (R ⊗[E] A)ˣ, u ∈ ((sE).baseChange R).unitary ∧
    u⁻¹ * pUnit v x * u = pUnit v y ∧
    (∀ i, b.repr (u : R ⊗[E] A) i ∈ v.adicCompletionIntegers E) ∧
    (∀ i, b.repr ((u⁻¹ : (R ⊗[E] A)ˣ) : R ⊗[E] A) i ∈ v.adicCompletionIntegers E)

/-- Local unitary conjugators can be chosen with integral coordinates, for the
unit and its inverse, at almost every finite place of the totally real field. -/
def HasCofiniteIntegralUnitaryConjugators (x y : (s).FiniteAdelicPoints) : Prop :=
  ∀ᶠ v : FinitePlace E in cofinite, D.HasIntegralUnitaryConjugatorAt x y v

omit [IsTotallyReal E] in
private theorem finiteCompletionUnit_ext {d : ℕ} (b : Module.Basis (Fin d) E A)
    {a₁ a₂ : (Af ⊗[ℚ] A)ˣ}
    (h : ∀ v : FinitePlace E, finiteCompletionUnit v a₁ = finiteCompletionUnit v a₂) :
    a₁ = a₂ := by
  apply Units.ext
  apply (e).injective
  apply ext_evalTensor b
  intro v
  exact congrArg Units.val (h v)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local unitary conjugacy everywhere, with integral choices at almost every
finite place, yields finite adelic conjugacy of equal-multiplier similitudes. -/
theorem isConj_finiteAdelic_of_localUnitary_of_cofiniteIntegral
    {x y : (s).FiniteAdelicPoints}
    (hν : (sAf).multiplier x = (sAf).multiplier y)
    (hlocal : ∀ v : FinitePlace E,
      IsTwistedConjugate ((sE).baseChange (FiniteCompletion E v)).unitary (MonoidHom.id _)
        (pUnit v x) (pUnit v y))
    (hcofinite : D.HasCofiniteIntegralUnitaryConjugators x y) :
    IsConj x y := by
  classical
  let b := D.totallyRealBasis
  have hex (v : FinitePlace E) :
      let R := FiniteCompletion E v
      ∃ u : (R ⊗[E] A)ˣ, u ∈ ((sE).baseChange R).unitary ∧
        u⁻¹ * pUnit v x * u = pUnit v y ∧
        (D.HasIntegralUnitaryConjugatorAt x y v →
          (∀ i, (b.baseChange R).repr (u : R ⊗[E] A) i ∈ v.adicCompletionIntegers E) ∧
          (∀ i, (b.baseChange R).repr ((u⁻¹ : (R ⊗[E] A)ˣ) : R ⊗[E] A) i ∈
            v.adicCompletionIntegers E)) := by
    by_cases h : D.HasIntegralUnitaryConjugatorAt x y v
    · obtain ⟨u, hu, he, hint, hinv⟩ := h
      exact ⟨u, hu, he, fun _ => ⟨hint, hinv⟩⟩
    · obtain ⟨u, hu, he⟩ := hlocal v
      exact ⟨u, hu, he, fun hv => (h hv).elim⟩
  choose u hu he hi using hex
  have hInt : EventuallyIntegral b (fun v => (u v).val) :=
    hcofinite.mono fun v hv => (hi v hv).1
  have hInv : EventuallyIntegral b (fun v => ((u v)⁻¹).val) :=
    hcofinite.mono fun v hv => (hi v hv).2
  let uE := unitsOfCoordinates b u hInt hInv
  let eU := Units.mapEquiv (e).toMulEquiv
  let a := eU.symm uE
  have haE : eU a = uE := eU.apply_symm_apply uE
  have ha (v : FinitePlace E) : finiteCompletionUnit v a = u v := by
    change Units.map (evalTensor v).toMonoidHom (eU a) = u v
    rw [haE, unitsOfCoordinates_eval]
  have haU : a ∈ (sAf).unitary := by
    rw [AlgebraInvolution.mem_unitary_iff]
    apply (e).injective
    rw [map_mul, map_one, D.finiteAdelicScalarEquiv_map_involution]
    apply ext_evalTensor b
    intro v
    rw [map_mul, map_one]
    have hstar : evalTensor v ((sE).baseChange AE (e (a : Af ⊗[ℚ] A))) =
        (sE).baseChange (FiniteCompletion E v) (evalTensor v (e (a : Af ⊗[ℚ] A))) :=
      (sE).changeCoefficients_involution (eval v) _
    have hav := congrArg Units.val (ha v)
    change evalTensor v (e (a : Af ⊗[ℚ] A)) = (u v).val at hav
    rw [hstar, hav]
    exact (((sE).baseChange (FiniteCompletion E v)).mem_unitary_iff (u v)).mp (hu v)
  let c := (sAf).unitaryInclusion ⟨a, haU⟩
  refine isConj_iff.mpr ⟨c⁻¹, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change a⁻¹ * (sAf).underlyingUnit x * a⁻¹⁻¹ = (sAf).underlyingUnit y
    apply finiteCompletionUnit_ext b
    intro v
    let project := finiteCompletionUnit (A := A) v
    change project (a⁻¹ * (sAf).underlyingUnit x * a⁻¹⁻¹) = project ((sAf).underlyingUnit y)
    rw [inv_inv, project.map_mul, project.map_mul, map_inv, show project a = u v from ha v]
    exact he v
  · change (1 : Afˣ)⁻¹ * ((sAf).multiplier x) * (1 : Afˣ)⁻¹⁻¹ = (sAf).multiplier y
    rw [inv_inv, inv_one, one_mul, mul_one]
    exact hν

end Langlands.Shimura.CentralSimpleUnitaryData
