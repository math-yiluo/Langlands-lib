import Langlands.Shimura.PEL.HarrisKottwitzReferenceReduction
import Langlands.Shimura.PEL.HarrisKottwitzPeriodShift

/-! # Frobenius shifts of reduced reference coordinates -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open scoped TensorProduct KottwitzLocal
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration

variable [Module.Finite ℚ A] [IsCMField K]
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)

private local instance (X : PadicField.{0} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

local notation "J" => T.extension.field.Carrier
local notation "G" => T.ExtensionPoints
local notation "emb" => T.extension.embedding.restrictScalars ℚ
local notation "B" => T.geometric
local notation "ν" => (PadicAlgCl.valued p).v
local notation "μ" => AlgebraInvolution.Points.multiplier D.rationalInvolution J
local notation "ρ" => frobeniusPerm K p θ
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L K) τ₀
local notation "hn" => (Nat.zero_lt_one.trans D.rank_gt_one)
local notation "M" => pointMatrices B emb
local notation "H" => T.extensionSubgroup
local notation "R" => matrixOrder B emb

variable {k : Type} [Field k] (r₀ : ResidueField (geometricIntegers p) →+* k)
local notation "red" => r₀.comp (residue (geometricIntegers p))
open KottwitzUnramified.PadicCharts
open AlgebraInvolution hiding map_one map_mul
open HarrisKottwitzPrimeLocalTuple
local notation "V" => (J ⊗[ℚ] A)
local notation "V₀" => ((K →+* ℂ) → Matrix (Fin n) (Fin n) k)
local notation "U" => T.extension
local notation "O" => virtualIntegers T.extension
local notation "ι" => IsScalarTower.toAlgHom ℚ ℚ_[p] J
local notation "f" => (changeCoefficients (A := A) ι)

variable {Dat : HarrisKottwitzPrimeLocalDatum D C p} (b : ReferenceGenerator Dat)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
local notation "w" => b.extUnit T.extension
local notation "Λ" => periodReference T.extension Dat
local notation "ψ" => b.completedChart c Kp he

local notation "F" => changeCoefficients (A := A) (T.extension.frobenius.toAlgHom.restrictScalars ℚ)
local notation "τ" => integerFrob T.extension
variable (Dat) (s : ℕ)

/-- The arithmetic Frobenius on the reference lattice. -/
def referenceFrob : Λ →+ Λ where
  toFun x := ⟨F x.val, periodFrob_reference T.extension _ x.property⟩
  map_add' x y := Subtype.ext (map_add (F) x.val y.val)
  map_zero' := Subtype.ext (map_zero (F))

local notation "φ" => referenceFrob T Dat
omit [Module.Finite ℚ A] [IsCMField K] in
theorem referenceFrob_val (x : Λ) : ((φ)^[s] x).val = (F)^[s] x.val := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (F), ← ih]; rfl

omit [Module.Finite ℚ A] [IsCMField K] in
theorem referenceFrob_surjective : Function.Surjective (φ) := by
  intro x
  let r := T.extension.cyclic.pos
  refine ⟨(φ)^[localDegree p θ C.hodgeFunction * j - 1] x, ?_⟩
  rw [← Function.iterate_succ_apply' (φ), show (localDegree p θ C.hodgeFunction * j - 1).succ = _ from Nat.sub_add_cancel r]
  apply Subtype.ext
  rw [referenceFrob_val, periodFrob_iterate, T.extension.cyclic.pow_eq_one]
  change changeCoefficients (AlgHom.id ℚ J) x.val = x.val
  rw [changeCoefficients_id]; rfl

omit [Module.Finite ℚ A] [IsCMField K] in
theorem referenceFrob_smul (a : O) (x : Λ) : (φ)^[s] (a • x) = (τ)^[s] a • (φ)^[s] x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' (τ),Function.iterate_succ_apply' (φ) s x]
    apply Subtype.ext
    exact coefficient_smul _ ((τ)^[s] a).val ((φ)^[s] x).val

variable {Dat}
namespace ReferenceGenerator
/-- Reduction in the chart after a Frobenius shift of the reference vector. -/
def shiftedReduction (he : c.level = Kp.level.subgroup) : Λ →+ V₀ where
  toFun x := b.reduce T r₀ Kp he ((φ)^[s] x)
  map_add' x y := by rw [iterate_map_add, map_add]
  map_zero' := by rw [iterate_map_zero, map_zero]

local notation "q" => b.shiftedReduction T r₀ Kp s he

theorem shifted_span : Submodule.span k (Set.range q) = ⊤ := by
  change Submodule.span k (Set.range ((b.reduce T r₀ Kp he) ∘ (φ)^[s])) = ⊤
  rw [Set.range_comp, ((referenceFrob_surjective T Dat).iterate s).range_eq, Set.image_univ,
    b.reduce_span]

theorem shifted_smul (a : O) (x : Λ) : q (a • x) = chartReduction T r₀ ((τ)^[s] a) • q x := by
  change b.reduce T r₀ Kp he ((φ)^[s] (a • x)) = _
  rw [referenceFrob_smul, b.reduce_smul]
  rfl

theorem shifted_left (a : Dat.order) (x y : Λ) (hy : y.val = (1 ⊗ₜ[ℚ] (a : A)) * x.val) :
    q y = orderReduction B r₀ ψ a * q x := by
  apply b.reduce_left
  rw [referenceFrob_val,referenceFrob_val,hy,periodFrob_iterate,periodFrob_iterate,map_mul,
    changeCoefficients_tmul,map_one]

end ReferenceGenerator

variable {δ : T.ExtensionPoints}
local notation "δₛ" => (T.twist)^[s] δ

omit [Module.Finite ℚ A] [IsCMField K] [IsScalarTower E K A] in
private theorem twist_scaled : (p : J) • (δₛ).val.1.inv = (F)^[s] ((p : J) • δ.val.1.inv) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (F), ← ih, coefficient_smul, map_natCast]
    rfl

theorem MatrixBounds.twist_iterate (h : MatrixBounds (D := D) B (U) δ) : MatrixBounds (D := D) B (U) (δₛ) := by
  refine ⟨?_, ?_⟩
  · induction s with
    | zero => exact h.1
    | succ s ih => rw [Function.iterate_succ_apply']; exact (frobenius_mem_testOrder T _).mpr ih
  · rw [twist_scaled]
    induction s with
    | zero => exact h.2
    | succ s ih => rw [Function.iterate_succ_apply']; exact (frobenius_mem_testOrder T _).mpr ih

theorem ReferenceGenerator.shifted_phi (h : MatrixBounds (D := D) B (U) (δₛ)) (x y : Λ)
    (hy : y.val = (p : J) • virtualPhi (D := D) (U) δ x.val) :
    b.shiftedReduction T r₀ Kp s he y = b.shiftedReduction T r₀ Kp (s+1) he x *
      testReduction T r₀ (MatrixBounds.scaledInverse (T := T) (δ := δₛ) h) := by
  apply b.reduce_right
  rw [referenceFrob_val, referenceFrob_val,hy,Function.iterate_succ_apply]
  change (F)^[s] ((p : J) • (F x.val * δ.val.1.inv)) = (F)^[s] (F x.val) * ((p : J) • (δₛ).val.1.inv)
  rw [twist_scaled, ← mul_smul_comm, periodFrob_iterate, periodFrob_iterate,periodFrob_iterate, map_mul]

omit [IsScalarTower E K A] [IsCMField K] in
/-- Each arithmetic twist is in the original twisted conjugacy class. -/
theorem hasHodgeTranslate_of_iterate (h : HasHodgeTranslate T (δₛ)) : HasHodgeTranslate T δ := by
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨y,hy⟩ := h
    apply ih
    refine ⟨(T.twist)^[s] δ * y, ?_⟩
    rwa [mul_inv_rev, mul_assoc y⁻¹, inv_mul_cancel, mul_one, map_mul, ← mul_assoc]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
