import Langlands.Shimura.PEL.HarrisKottwitzVirtualNormRatio
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittValuation

/-! # The parity test for the order of a change of form -/
noncomputable section
open NumberField Langlands.Global Langlands.CentralSimple Langlands.Global.AdelicFunctoriality
open scoped NumberField
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal KottwitzUnramified KottwitzDual
namespace VirtualChange
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {γ : D.rationalInvolution.similitudes} (hD : D.IsDivision)
local notation "M" => D.similitudeSubfield γ
local notation "T" => D.similitudeSubfieldFixed γ hD

/-- The full rational norm of a change is the square of the norm from the fixed field. -/
theorem norm_change (b : VirtualChange (D := D) γ) :
    Algebra.norm ℚ b.val.val = (normUnit hD b).val ^ 2 := by
  let := D.similitudeSubfieldField γ hD
  let := D.finite
  let : Algebra E M := D.similitudeSubfieldBaseAlgebra γ
  let : IsScalarTower E K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FiniteDimensional E M := Module.Finite.trans K M
  let : NumberField T := NumberField.of_module_finite E T
  let : Algebra.IsQuadraticExtension T M := ⟨D.similitudeSubfieldFixed_finrank γ hD⟩
  change Algebra.norm ℚ (algebraMap T M (fixedUnit hD b).val) =
    (Algebra.norm ℚ (fixedUnit hD b).val) ^ 2
  rw [← Algebra.norm_norm (R := ℚ) (S := ↥(T)), Algebra.norm_algebraMap,
    D.similitudeSubfieldFixed_finrank γ hD, map_pow]

variable (p : ℕ) [Fact p.Prime]
/-- The order at `p` of the rational norm of the fixed-field unit. -/
def changeOrder (b : VirtualChange (D := D) γ) : ℤ := rationalOrder p (normUnit hD b)

variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "F" => FractionRing (WittVector p k)
variable [Algebra ℚ (FractionRing (WittVector p k))]
local notation "ρ" => algebraMap ℚ F
local notation "ord" => wittOrder p k

private theorem order_norm (b : VirtualChange (D := D) γ) :
    ord ((ρ) (Algebra.norm ℚ b.val.val)) = 2 * changeOrder hD p b := by
  rw [norm_change hD, map_pow, wittOrder_pow, wittOrder_rational]; rfl

omit [PerfectRing k p] in
include hD in
private theorem norm_ne (b : VirtualChange (D := D) γ) :
    (ρ) (Algebra.norm ℚ b.val.val) ≠ 0 := by
  rw [norm_change hD, map_pow]
  exact pow_ne_zero _ ((normUnit hD b).isUnit.map (ρ)).ne_zero

private theorem compare_orders (b b₀ : VirtualChange (D := D) γ) (m : ℕ) (hm : 4 ∣ m)
    (d : (F)ˣ) (e o z : F) (g : ℚ) (s t : ℤ)
    (he : e ≠ 0) (ho : o ≠ 0) (hz : z ≠ 0) (hg : g ≠ 0)
    (hidx : ord ((ρ) g) = ord o + 2 * t) (ht : Even t) (hs : ord z = 2 * s)
    (h : (ρ) (Algebra.norm ℚ b.val.val) * (e ^ 2 * o) =
      d.val ^ m * ((ρ) g * (z * (ρ) (Algebra.norm ℚ b₀.val.val)))) :
    Even (changeOrder hD p b) ↔ (Even (changeOrder hD p b₀) ↔ Even (ord e + s)) := by
  have hg' := (map_ne_zero (ρ)).mpr hg
  have hb := norm_ne (k := k) hD p b
  have h₀ := norm_ne (k := k) hD p b₀
  have hv := congrArg (wittOrder p k) h
  rw [wittOrder_mul _ _ hb (mul_ne_zero (pow_ne_zero _ he) ho),
    wittOrder_mul _ _ (pow_ne_zero _ he) ho,
    wittOrder_mul _ _ (pow_ne_zero _ d.ne_zero) (mul_ne_zero hg' (mul_ne_zero hz h₀)),
    wittOrder_mul _ _ hg' (mul_ne_zero hz h₀), wittOrder_mul _ _ hz h₀,
    order_norm hD, order_norm hD, wittOrder_pow, wittOrder_pow, hidx, hs] at hv
  obtain ⟨l, rfl⟩ := hm
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, mul_assoc (4 : ℤ)] at hv
  simp only [Int.even_iff] at ht ⊢
  omega

variable {p} {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]

include hD in
/-- The determinant comparison converts the real parity test into a relation
between the two local norm tests at `p`. -/
theorem evenAt_of_periodDet (θ : ℂ →+* PadicAlgCl p) (τ : L →+* ℂ)
    (hu : IsUnramifiedAt (rationalPrimePlace p) L)
    (b b₀ : VirtualChange (D := D) γ) (m : ℕ) (hm : 4 ∣ m)
    (d : (F)ˣ) (e o z : F) (g : ℚ) (s t : ℤ)
    (he : e ≠ 0) (ho : o ≠ 0) (hz : z ≠ 0) (hg : g ≠ 0)
    (hidx : ord ((ρ) g) = ord o + 2 * t) (ht : frobeniusPerm L p θ τ ≠ τ → Even t)
    (hs : ord z = 2 * s)
    (h : (ρ) (Algebra.norm ℚ b.val.val) * (e ^ 2 * o) =
      d.val ^ m * ((ρ) g * (z * (ρ) (Algebra.norm ℚ b₀.val.val))))
    (hr : b₀.EvenAt L ℝ 1 ↔ frobeniusPerm L p θ τ = τ ∨ Even (ord e + s)) :
    b.EvenAt L ℚ_[p] 1 ↔ (b₀.EvenAt L ℚ_[p] 1 ↔ b₀.EvenAt L ℝ 1) := by
  rw [hr, evenAt_normUnit hD, evenAt_normUnit hD, isRationalTensorNorm_padic_iff θ τ hu,
    isRationalTensorNorm_padic_iff θ τ hu]
  by_cases hf : frobeniusPerm L p θ τ = τ
  · simp only [hf, true_or]
  simp only [hf, false_or]
  exact compare_orders hD p b b₀ m hm d e o z g s t he ho hz hg hidx (ht hf) hs h

end VirtualChange
end Langlands.Shimura.PEL.KottwitzPointCount
