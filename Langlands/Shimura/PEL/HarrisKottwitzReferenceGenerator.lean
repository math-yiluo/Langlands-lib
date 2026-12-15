import Langlands.Shimura.PEL.HarrisKottwitzPeriodLatticeFrame
import Langlands.Shimura.PEL.HarrisKottwitzPeriodRightOrder

/-! # Simultaneous coordinates for the two orders of the reference lattice -/
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Shimura.KottwitzUnramified.PadicCharts
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple
open KottwitzLocal KottwitzDual KottwitzUnramified KottwitzUnramified.PadicCharts
open AlgebraInvolution hiding map_one map_mul
set_option linter.unusedSectionVars false
open private stableLatticeGenerator from Langlands.Shimura.PEL.RegularPadicLatticeIsometry

private def conjugation {R S : Type} [CommRing R] [Ring S] [Algebra R S] (u : Sˣ) : S ≃ₐ[R] S where
  toFun x := u.inv * x * u.val
  invFun x := u.val * x * u.inv
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  map_mul' x y := by simp [mul_assoc]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, u.inv_val, mul_one]

private theorem right_iff {R S : Type} [CommRing R] [Ring S] [Algebra R S]
    (Λ : Submodule R S) (O : Subalgebra R S) (b : Sˣ)
    (h : ∀ x, x ∈ Λ ↔ x * b.inv ∈ O) (x : S) :
    x ∈ regularOrder Λ ↔ b.val * x * b.inv ∈ O := by
  constructor
  · intro hx
    exact (h _).mp (hx _ ((h _).mpr (by rw [b.val_inv]; exact one_mem _)))
  · intro hx y hy
    apply (h _).mpr
    simpa [mul_assoc] using mul_mem ((h y).mp hy) hx

variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀)}
  {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}

local notation "B" => (ℚ_[p] ⊗[ℚ] A)
local notation "v" => rationalPrimePlace p

/-- A unit identifying the base lattice with the completed left order. -/
structure ReferenceGenerator (Dat : HarrisKottwitzPrimeLocalDatum D C p) where
  unit : (B)ˣ
  mem : ∀ x, x ∈ Dat.lattice ↔ x * unit.inv ∈ Dat.completedOrderSpan

/-- A generator obtained by writing the stable lattice as a principal left ideal. -/
def referenceGenerator (Kp : PrimeLocalHyperspecialLevel D C p Dat) : ReferenceGenerator Dat := by
  let : Submodule.IsLattice ℚ_[p] Dat.lattice := ⟨Dat.lattice_fg, Dat.lattice_span⟩
  let chart := Dat.completedOrderChart Kp.hyperspecial.2.choose.charts
  let ε := padicMatrixChart chart.charts
  let Q := stableLatticeGenerator chart.charts Dat.lattice
    (fun a ha x hx => Dat.mul_mem_of_completedOrderSpan Dat.lattice Dat.order_mul_mem_lattice
        ((chart.mem_iff a).mp ha) hx)
  let b := Units.map ε.symm.toMonoidHom Q.val
  refine ⟨b, fun x => ?_⟩
  have hb : ε b.inv = Q.val.inv := ε.apply_symm_apply _
  rw [← chart.mem_iff]
  change x ∈ Dat.lattice ↔ ε (x * b.inv) ∈ _
  rw [map_mul, hb]
  exact Q.property x

namespace ReferenceGenerator
variable (b : ReferenceGenerator Dat)
local notation "u" => b.unit

theorem right (φ : PlaceCharts K A v n) (x : B) : x ∈ regularOrder Dat.lattice ↔
    (u).val * x * (u).inv ∈ Dat.completedOrderSpan := by
  let H := Dat.completedOrderChart φ
  let S := chartOrder H.charts
  exact (right_iff Dat.lattice S (u) (fun y => (b.mem y).trans (H.mem_iff _).symm) x).trans
    (H.mem_iff _)

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- Conjugate the place charts by the matrix of the generator at each place. -/
def charts : PlaceCharts K A v n := fun w =>
  (c.charts w).trans (conjugation (Units.map ((Pi.evalMonoidHom _ w).comp
    (padicMatrixChart c.charts).toMonoidHom) (u)))

theorem charts_apply (x : B) : padicMatrixChart (b.charts c) x =
    padicMatrixChart c.charts ((u).inv * x * (u).val) := by
  rw [map_mul, map_mul]
  rfl

variable (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)

/-- The left order chart transported from the prescribed right order chart. -/
def completedChart (he : c.level = Kp.level.subgroup) : Dat.CompletedOrderChart where
  charts := b.charts c
  mem_iff x := by
    rw [b.charts_apply]
    change (u).inv * x * (u).val ∈ chartOrder c.charts ↔ _
    rw [← referenceRightOrder_eq Kp c he, b.right c.charts]
    simp [mul_assoc]

variable {r : ℕ} (U : FrobeniusExtension.{0} p r)
private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "V" => (J ⊗[ℚ] A)
local notation "ι" => IsScalarTower.toAlgHom ℚ ℚ_[p] J
local notation "f" => (changeCoefficients (A := A) ι)
local notation "Λ" => periodReference U Dat

/-- The same generator over the unramified coefficient field. -/
def extUnit : (V)ˣ := Units.map (f).toMonoidHom (u)

local notation "w" => b.extUnit U

theorem period_mem (x : V) : x ∈ Λ ↔ x * (w).inv ∈ periodOrder U Dat := by
  let g := LinearMap.mulRight O (w).inv
  have he : (Λ).map g = (periodOrder U Dat).toSubmodule := by
    rw [periodOrder_completed]
    change (Submodule.span O (f '' (Dat.lattice : Set B))).map g =
      Submodule.span O (f '' (Dat.completedOrderSpan : Set B))
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨a * (u).inv, (b.mem _).mp ha, map_mul _ _ _⟩
    · rintro ⟨a,ha,rfl⟩
      refine ⟨_,⟨a * (u).val, (b.mem _).mpr (by simpa [mul_assoc] using ha),rfl⟩,?_⟩
      change f (a * (u).val) * f (u).inv = f a
      rw [← map_mul, mul_assoc, (u).val_inv, mul_one]
  change x ∈ Λ ↔ g x ∈ (periodOrder U Dat).toSubmodule
  rw [← he]
  refine ⟨fun hx => ⟨x,hx,rfl⟩, ?_⟩
  rintro ⟨y,hy,hxy⟩
  have h := congrArg (fun z => z * (w).val) hxy
  change y * (w).inv * (w).val = x * (w).inv * (w).val at h
  simp [mul_assoc] at h
  exact h ▸ hy

theorem period_right (x : V) : x ∈ periodRightOrder U Dat ↔
    (w).val * x * (w).inv ∈ periodOrder U Dat :=
  right_iff (Λ) (periodOrder U Dat) (w) (b.period_mem U) x

theorem period_coordinates (x : V) : x ∈ Λ ↔ (w).inv * x ∈ periodRightOrder U Dat := by
  rw [b.period_right, b.period_mem]
  simp

end ReferenceGenerator
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
