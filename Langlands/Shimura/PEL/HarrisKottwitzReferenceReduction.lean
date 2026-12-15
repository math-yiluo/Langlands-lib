import Langlands.Shimura.PEL.HarrisKottwitzTestReduction
import Langlands.Shimura.PEL.HarrisKottwitzReferenceGenerator
import Langlands.Shimura.PEL.HarrisKottwitzOrderReduction

/-! # Geometric reduction of the reference lattice in generator coordinates -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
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

/-- The reduction on the coefficient ring coming from the geometric test chart. -/
def chartReduction : (O) →+* k := (red).comp
  (((emb).toRingHom.comp (O).subtype).codRestrict (geometricIntegers p) (fun a => a.property))

variable {Dat : HarrisKottwitzPrimeLocalDatum D C p} (b : ReferenceGenerator Dat)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
local notation "w" => b.extUnit T.extension
local notation "Λ" => periodReference T.extension Dat
local notation "ψ" => b.completedChart c Kp he

namespace ReferenceGenerator
include he in
theorem test_mem (x : V) : x ∈ Λ ↔ (w).inv * x ∈ R := by
  rw [b.period_coordinates]
  change _ ∈ (periodRightOrder (U) Dat).toSubmodule ↔ _
  rw [periodRightOrder_eq T Kp he]
  rfl

/-- Move a lattice vector to the test order by left division by the generator. -/
def toTest (he : c.level = Kp.level.subgroup) : (Λ) →+ (R) where
  toFun x := ⟨(w).inv * x.val, (b.test_mem T Kp he _).mp x.property⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_add' _ _ := Subtype.ext (mul_add _ _ _)

/-- Geometric coordinates of a period lattice vector in the residue field. -/
def reduce (he : c.level = Kp.level.subgroup) : (Λ) →+ V₀ :=
  (testReduction T r₀).toAddMonoidHom.comp (b.toTest T Kp he)

local notation "q" => b.reduce T r₀ Kp he

theorem reduce_smul (a : O) (x : Λ) : q (a • x) = chartReduction T r₀ a • q x := by
  ext i s t
  change testReduction T r₀ (b.toTest T Kp he (a • x)) i s t =
    chartReduction T r₀ a * testReduction T r₀ (b.toTest T Kp he x) i s t
  rw [testReduction_apply, testReduction_apply]
  change _ = (red) ⟨emb a.val, a.property⟩ * _
  rw [← map_mul (red)]
  apply congrArg (red)
  apply Subtype.ext
  change (B).coordinatesOver emb ((w).inv * (a.val • x.val)) i s t =
    emb a.val * (B).coordinatesOver emb ((w).inv * x.val) i s t
  rw [mul_smul_comm, (B).coordinatesOver_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]

private local instance (v₁ : Langlands.Global.FinitePlace ℚ) : Algebra ℚ (v₁.adicCompletion ℚ) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v₁

private theorem base_entries (x : ℚ_[p] ⊗[ℚ] A) (i : K →+* ℂ) :
    (B).coordinatesOver emb (f x) i =
      (padicMatrixChart c.charts x (harrisPlace p θ i)).map ((B).placeEmbedding i) := by
  let β := (baseFieldEquiv p).symm.toAlgHom
  have hι : (emb).comp ι = (baseEmbedding p).comp β := by
    ext a
    change T.extension.embedding (algebraMap ℚ_[p] J a) =
      algebraMap ℚ_[p] (PadicAlgCl p) ((baseFieldEquiv p) ((baseFieldEquiv p).symm a))
    rw [AlgHom.commutes, AlgEquiv.apply_symm_apply]
  change (B).coordinates (changeCoefficients emb (f x)) i = _
  rw [← AlgHom.comp_apply, ← changeCoefficients_comp, hι, changeCoefficients_comp, AlgHom.comp_apply]
  exact (B).extendsChart _ _

theorem conjugate_reduction (a : Dat.order) (z : R)
    (hz : z.val = (w).inv * (1 ⊗ₜ[ℚ] (a : A)) * (w).val) :
    testReduction T r₀ z = orderReduction B r₀ ψ a := by
  let y := (1 : ℚ_[p]) ⊗ₜ[ℚ] (a : A)
  have heq : z.val = f (b.unit.inv * y * b.unit.val) := by
    rw [hz, map_mul, map_mul]
    unfold y
    rw [changeCoefficients_tmul, map_one]
    rfl
  ext i s t
  rw [testReduction_apply]
  change (red) _ = (red) (placeInteger B i (orderCoordinates ψ a (harrisPlace p θ i) s t))
  apply congrArg (red)
  apply Subtype.ext
  change (B).coordinatesOver emb z.val i s t = _
  rw [heq, base_entries, ← b.charts_apply]
  have hh : integralMatrixInclusion p K n (orderCoordinates ψ a) =
      padicMatrixChart (b.charts c) y := orderCoordinates_spec ψ a
  rw [← hh]
  rfl

private theorem extUnit_mem : (w).val ∈ Λ := by
  rw [b.period_mem, (w).val_inv]
  exact one_mem _

include b in
theorem left_mem (a : Dat.order) (x : V) (hx : x ∈ Λ) :
    (1 ⊗ₜ[ℚ] (a : A)) * x ∈ Λ := by
  rw [b.period_mem, mul_assoc]
  apply mul_mem _ ((b.period_mem _ _).mp hx)
  exact Algebra.subset_adjoin ⟨_, a.property, rfl⟩

private def conjugate (he : c.level = Kp.level.subgroup) (a : Dat.order) : R :=
  b.toTest T Kp he ⟨_, b.left_mem T a _ (b.extUnit_mem T)⟩

private theorem conjugate_val (a : Dat.order) : (b.conjugate T Kp he a).val =
    (w).inv * (1 ⊗ₜ[ℚ] (a : A)) * (w).val := (mul_assoc _ _ _).symm

theorem reduce_left (a : Dat.order) (x y : Λ) (hy : y.val = (1 ⊗ₜ[ℚ] (a : A)) * x.val) :
    q y = orderReduction B r₀ ψ a * q x := by
  rw [← b.conjugate_reduction T r₀ Kp he a _ (b.conjugate_val T Kp he a)]
  change testReduction T r₀ _ = _ * testReduction T r₀ (b.toTest T Kp he x)
  rw [← map_mul]
  apply congrArg (testReduction T r₀)
  apply Subtype.ext
  rw [Subring.coe_mul, b.conjugate_val]
  change (w).inv * y.val = _ * ((w).inv * x.val)
  rw [hy]
  simp [mul_assoc]

theorem reduce_span : Submodule.span k (Set.range q) = ⊤ := by
  apply top_unique
  rw [← orderReduction_span B r₀ ψ T.cmUnramified]
  apply Submodule.span_mono
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨_,b.left_mem T a _ (b.extUnit_mem T)⟩,
    b.conjugate_reduction T r₀ Kp he a _ (b.conjugate_val T Kp he a)⟩

theorem reduce_right (a : R) (x y : Λ) (hy : y.val = x.val * a.val) :
    q y = q x * testReduction T r₀ a := by
  change testReduction T r₀ _ = testReduction T r₀ (b.toTest T Kp he x) * _
  rw [← map_mul]
  apply congrArg (testReduction T r₀)
  apply Subtype.ext
  change (w).inv * y.val = (w).inv * x.val * a.val
  rw [hy, mul_assoc]

end ReferenceGenerator
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
