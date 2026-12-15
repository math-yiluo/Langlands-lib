import Langlands.Shimura.PEL.HarrisKottwitzTupleFrame
import Langlands.Shimura.PEL.HarrisKottwitzPeriodRightOrder

/-! # Integral bounds for the point of a Harris tuple frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open scoped TensorProduct
open scoped Matrix
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF' periodFraction periodDVR
open VirtualDatum
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzDual KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L₀ : Type} [Field L₀] [NumberField L₀] [IsCMField L₀]
  [Algebra.IsQuadraticExtension ℚ L₀] [Algebra L₀ K] {τ₀ : L₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L₀ K) τ₀)}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p}
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable {P : Prerequisites.{0}} {f : PrimeLocalRingOfIntegers K p →+* k}
  {X : HarrisKottwitzPrimeLocalTuple Dat P (Spec.map (CommRingCat.ofHom f))}
  {Δ : VirtualDieudonne p k}
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (X.abelian.pDivisibleGroup p)
local notation "S" => Module.Dual L (M).RationalSpace
local notation "F" => crystalF M
open HarrisKottwitzPrimeLocalTuple
variable {m : ℕ} {U : FrobeniusExtension.{0} p m}
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "μ" => homPToHom0 p _ _ X.polarization
variable [Algebra U.field.Carrier (FractionRing (WittVector p k))]
local notation "V" => (J ⊗[ℚ] A)
open AlgebraInvolution (changeCoefficients changeCoefficients_comp changeCoefficients_id)
local notation "Λ" => periodReference U Dat
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "ψ" => changeCoefficients (A := A) (τ).toAlgHom

/-- The two integrality bounds on a point in the geometric test chart. -/
def MatrixBounds (Y : GeometricChart c θ) (Z : FrobeniusExtension.{0} p m)
    (δ : D.rationalInvolution.Points Z.field.Carrier) : Prop :=
  δ.val.1.val ∈ matrixOrder Y (Z.embedding.restrictScalars ℚ) ∧
  (p : Z.field.Carrier) • δ.val.1.inv ∈ matrixOrder Y (Z.embedding.restrictScalars ℚ)

variable {u : End0 X.abelian}
    {hJ : ∀ a : U.field.Carrier, (WittVector.FractionRing.frobenius p k)^[m]
      (algebraMap U.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap U.field.Carrier (FractionRing (WittVector p k)) a}
    (B : TupleFrame X Δ U u hJ)

theorem TupleFrame.phi_reflects (x : V) (hx : virtualPhi U B.point x ∈ Λ) : x ∈ Λ := by
  rw [B.integral] at hx ⊢
  intro z
  rw [← sigma_integral, ← dualF_eval F, ← B.phi x]
  change (B.frame _).val ((M).rationalFrobenius (1 ⊗ₜ[W] z)) ∈ _
  rw [DieudonneModule.rationalFrobenius_tmul, map_one]
  exact hx _

theorem TupleFrame.phi_mul_p (x : V) (hx : x ∈ Λ) :
    (p : J) • virtualPhi U B.point x ∈ Λ := by
  rw [B.integral] at hx ⊢
  intro z
  have h := dualF_eval F (B.frame x).val ((M).rationalVerschiebung (1 ⊗ₜ[W] z))
  change dualF F (B.frame x).val ((M).rationalFrobenius _) = _ at h
  rw [DieudonneModule.rationalFV, map_smul, smul_eq_mul,
      DieudonneModule.rationalVerschiebung_tmul, map_one] at h
  rw [map_smul, Submodule.coe_smul_of_tower, ← algebraMap_smul L, map_natCast,
    LinearMap.smul_apply, smul_eq_mul, B.phi, h, sigma_integral]
  exact hx _

private theorem periodFrob_reference_surj (x : V) (hx : x ∈ Λ) :
    ∃ y ∈ Λ, ψ y = x := by
  have h (s : ℕ) : (ψ)^[s] x ∈ Λ := by
    induction s with
    | zero => exact hx
    | succ s ih => rw [Function.iterate_succ_apply']; exact periodFrob_reference U _ ih
  refine ⟨_, h (m-1), ?_⟩
  rw [← Function.iterate_succ_apply' (ψ) (m-1) x, show (m - 1).succ = m from Nat.sub_add_cancel U.cyclic.pos]
  change (changeCoefficients (U.frobenius.toAlgHom.restrictScalars ℚ))^[m] x = x
  rw [periodFrob_iterate, U.cyclic.pow_eq_one]
  change changeCoefficients (AlgHom.id ℚ J) x = x
  rw [changeCoefficients_id]; rfl

theorem TupleFrame.point_integral : B.point.val.1.val ∈ periodRightOrder U Dat := by
  intro x hx
  let y := changeCoefficients (τ).symm.toAlgHom (x * B.point.val.1.val)
  have he : ψ y = x * B.point.val.1.val := by
    unfold y
    rw [← AlgHom.comp_apply, ← changeCoefficients_comp,
      show (τ).toAlgHom.comp (τ).symm.toAlgHom = AlgHom.id ℚ J from
        AlgHom.ext fun a => (τ).apply_symm_apply a, changeCoefficients_id]
    rfl
  rw [← he]
  apply periodFrob_reference
  apply B.phi_reflects
  change ψ y * B.point.val.1.inv ∈ Λ
  rwa [he, mul_assoc, B.point.val.1.val_inv, mul_one]

theorem TupleFrame.inverse_bound : (p : J) • B.point.val.1.inv ∈ periodRightOrder U Dat := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := periodFrob_reference_surj x hx
  rw [mul_smul_comm]
  exact B.phi_mul_p y hy

open scoped KottwitzLocal
variable [Module.Finite ℚ A] [IsCMField K] {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)

theorem TupleFrame.matrixBounds {u : End0 X.abelian}
    [Algebra T.extension.field.Carrier (FractionRing (WittVector p k))]
    {hJ : ∀ a : T.extension.field.Carrier, (WittVector.FractionRing.frobenius p k)^[localDegree p θ C.hodgeFunction * j]
      (algebraMap T.extension.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap T.extension.field.Carrier (FractionRing (WittVector p k)) a}
    (B : TupleFrame X Δ T.extension u hJ)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup) :
    MatrixBounds T.geometric T.extension B.point := by
  have h := periodRightOrder_eq T Kp he
  change B.point.val.1.val ∈ testOrder T ∧
    (p : T.extension.field.Carrier) • B.point.val.1.inv ∈ testOrder T
  rw [← h]
  exact ⟨B.point_integral, B.inverse_bound⟩

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
