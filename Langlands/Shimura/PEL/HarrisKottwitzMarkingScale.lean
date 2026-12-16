import Langlands.Shimura.PEL.HarrisKottwitzMarkingCrystal
import Langlands.AbelianScheme.PolarizedFiniteLevel.CMActionAverage

/-! # A positive rational normalization of a crystalline polarization -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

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

namespace VirtualDatum.CrystalFrame

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {d : ℕ} {U : FrobeniusExtension.{0} p d}
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {B : AbelianScheme (Spec (CommRingCat.of k))} {Y : DualWitness B}
  {Δ : VirtualDieudonne p k}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace
variable {δ : D.rationalInvolution.Points U.field.Carrier}
  {action₀ : A →ₐ[ℚ] End0 B} {π : End0 B} {μ : Hom0 B (Y.dual P)}
  (e : CrystalFrame (C := C) U B Y Δ δ action₀ π μ)

/-- The rational part and the integral unit of a nonzero Witt fraction. -/
structure RationalScale (a : QWˣ) where
  q : ℚˣ
  positive : 0 < (q : ℚ)
  u : Wˣ
  factor : (a : QW) = ((q : ℚ) : QW) * algebraMap W QW u.val

/-- Factor numerator and denominator over the discrete valuation ring.
The scalar is a quotient of positive integral powers of `p`. -/
def rationalScale (a : QWˣ) : RationalScale a := by
  classical
  let : CharZero QW := charZero_of_injective_ringHom (DieudonneModule.padicToWittFraction p k).injective
  have h : Nonempty (RationalScale a) := by
    obtain ⟨y,z,hz,he⟩ := IsFractionRing.div_surjective W (a : QW)
    have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_div] at he
      exact a.ne_zero he.symm
    obtain ⟨m,u,hu⟩ := WittVector.exists_eq_pow_p_mul' y hy
    obtain ⟨n,v,hv⟩ := WittVector.exists_eq_pow_p_mul' z (nonZeroDivisors.ne_zero hz)
    have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hq : 0 < (p : ℚ)^m / (p : ℚ)^n := div_pos (pow_pos hp m) (pow_pos hp n)
    refine ⟨⟨Units.mk0 _ hq.ne', hq, u / v, ?_⟩⟩
    change (a : QW) = (↑((p : ℚ)^m / (p : ℚ)^n) : QW) *
      algebraMap W QW (u.val * (↑v⁻¹ : W))
    rw [← he, hu, hv, map_mul, map_mul, map_pow, map_pow, map_natCast,
      map_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast]
    have hi : algebraMap W QW (↑v⁻¹ : W) = (algebraMap W QW v.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hi, mul_div_mul_comm, div_eq_mul_inv (algebraMap W QW u.val)]
  exact Classical.choice h

open CrystalPeriod
variable (Dat : HarrisKottwitzPrimeLocalDatum D C p)

/-- The rescaled rational polarization, before changing the abelian variety. -/
def normalized : Hom0 B (Y.dual P) := (↑(rationalScale e.scale).q⁻¹ : ℚ) • μ

omit [IsScalarTower ℚ K A] in
theorem normalized_polarization (hμ : Y.IsRationalPolarization P μ) :
    Y.IsRationalPolarization P e.normalized := by
  apply Y.isRationalPolarization_pos_smul P hμ
  rw [Units.val_inv_eq_inv_val]
  exact inv_pos.mpr (rationalScale e.scale).positive

/-- The rational normalization suffices to recover the integral dual. -/
theorem normalized_perfect (hμ : Y.IsRationalPolarization P μ) (u : Module.Dual QW S) :
    (∀ z ∈ e.lattice Dat, u z ∈ (algebraMap W QW).range) ↔
      frameOperator e.i e.normalized u ∈ e.lattice Dat := by
  let : CharZero QW := charZero_of_injective_ringHom (DieudonneModule.padicToWittFraction p k).injective
  let r := rationalScale e.scale
  have eq : (↑(↑r.q⁻¹ : ℚ) : QW) = algebraMap W QW r.u.val * (↑e.scale⁻¹ : QW) := by
    rw [Units.val_inv_eq_inv_val e.scale, ← div_eq_mul_inv, eq_div_iff e.scale.ne_zero,
      r.factor, ← mul_assoc, ← Rat.cast_mul, Units.inv_mul, Rat.cast_one, one_mul]
  have h : frameOperator e.i e.normalized u =
      r.u.val • (((↑e.scale⁻¹ : QW) • frameOperator e.i μ) u) := by
    change frameOperator e.i ((↑r.q⁻¹ : ℚ) • μ) u = _
    unfold frameOperator
    rw [VirtualDieudonne.pull_smul, LinearMap.comp_apply, LinearMap.smul_apply, eq, mul_smul,
      IsScalarTower.algebraMap_smul]
    rfl
  rw [h, Submodule.smul_mem_iff_of_isUnit _ r.u.isUnit]
  exact (e.lattice_spec Dat hμ).perfect u

end VirtualDatum.CrystalFrame
end Langlands.Shimura.PEL.KottwitzPointCount
