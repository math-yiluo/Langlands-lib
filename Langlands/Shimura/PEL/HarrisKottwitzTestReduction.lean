import Langlands.Shimura.PEL.HarrisKottwitzBinaryPosition
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Geometric reduction of the test order and binary counts -/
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
set_option maxHeartbeats 450000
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
local notation "Ō" => geometricIntegers p
local notation "red" => r₀.comp (residue (geometricIntegers p))

/-- Integral matrix coordinates of the test order at one label. -/
def testEntries (i : K →+* ℂ) : R →+* Matrix (Fin n) (Fin n) (geometricIntegers p) := by
  let f (x : R) : Matrix (Fin n) (Fin n) (geometricIntegers p) := fun a b =>
    ⟨(B).coordinatesOver emb x.val i a b, x.property i a b⟩
  let g : Matrix (Fin n) (Fin n) (geometricIntegers p) →+* Matrix (Fin n) (Fin n) (PadicAlgCl p) := (geometricIntegers p).subtype.mapMatrix
  have hg : Function.Injective g := fun x y h => Matrix.ext fun a b =>
    Subtype.ext (congrArg (fun mtx : Matrix (Fin n) (Fin n) (PadicAlgCl p) => mtx a b) h)
  have hf (x : R) : g (f x) = (B).coordinatesOver emb x.val i := rfl
  exact {
    toFun := f
    map_one' := hg (by rw [hf, Subring.coe_one, map_one, Pi.one_apply, map_one])
    map_zero' := hg (by rw [hf, Subring.coe_zero, map_zero, Pi.zero_apply, map_zero])
    map_mul' := fun x y => hg (by rw [hf, Subring.coe_mul, map_mul, Pi.mul_apply, map_mul, hf, hf])
    map_add' := fun x y => hg (by rw [hf, Subring.coe_add, map_add, Pi.add_apply, map_add, hf, hf]) }

/-- Entrywise reduction of the test order into all geometric factors. -/
def testReduction : R →+* ((K →+* ℂ) → Matrix (Fin n) (Fin n) k) :=
  RingHom.pi fun i => (red).mapMatrix.comp (testEntries T i)

theorem testReduction_apply (x : R) (i : K →+* ℂ) (a b : Fin n) :
    testReduction T r₀ x i a b = (red) ⟨(B).coordinatesOver emb x.val i a b, x.property i a b⟩ := rfl

variable {T} {δ : T.ExtensionPoints}
variable (h : MatrixBounds T.geometric T.extension δ)

/-- The integral multiple of the inverse giving the image of the dual Frobenius. -/
def MatrixBounds.scaledInverse (h : MatrixBounds B T.extension δ) : R :=
  ⟨(p : J) • δ.val.1.inv, h.2⟩

private def levelUnit (x : H) : (R)ˣ where
  val := ⟨x.val.val.1.val, x.property.1⟩
  inv := ⟨x.val.val.1.inv, x.property.2⟩
  val_inv := Subtype.ext x.val.val.1.val_inv
  inv_val := Subtype.ext x.val.val.1.inv_val

private theorem scaledInverse_translate (x y : H) :
    MatrixBounds.scaledInverse (T := T) (δ := x.val * δ * y.val) (MatrixBounds.translate (T := T) (δ := δ) h x y) =
      (levelUnit (T := T) y).inv * MatrixBounds.scaledInverse (T := T) (δ := δ) h * (levelUnit (T := T) x).inv := by
  apply Subtype.ext
  change (p : J) • (pointTensorUnit (x.val * δ * y.val)⁻¹).val =
    (pointTensorUnit y.val⁻¹).val * ((p : J) • (pointTensorUnit δ⁻¹).val) * (pointTensorUnit x.val⁻¹).val
  simp only [mul_inv_rev, map_mul, Units.val_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]

private theorem scaledInverse_rank (x y : H) (i : K →+* ℂ) :
    (testReduction T r₀ (MatrixBounds.scaledInverse (T := T) (δ := x.val * δ * y.val) (MatrixBounds.translate (T := T) (δ := δ) h x y)) i).rank =
    (testReduction T r₀ (MatrixBounds.scaledInverse (T := T) (δ := δ) h) i).rank := by
  have hu (z : H) : IsUnit (testReduction T r₀ (levelUnit (T := T) z).inv i).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    exact ((levelUnit (T := T) z)⁻¹).isUnit.map ((Pi.evalRingHom _ i).comp (testReduction T r₀))
  rw [scaledInverse_translate (T := T) (δ := δ) h x y, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hu x), Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hu y)]

private theorem scaledInverse_diag {a : Cocharacter E n} (ha : IsCocharacterPoint hΦ B emb a δ)
    (hb : ∀ i j, labelledExponent hΦ a i j = 0 ∨ labelledExponent hΦ a i j = 1)
    (i : K →+* ℂ) : testEntries T i (MatrixBounds.scaledInverse (T := T) (δ := δ) h) =
      Matrix.diagonal fun j => if labelledExponent hΦ a i j = 1 then 1 else (p : geometricIntegers p) := by
  have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply Matrix.ext
  intro j l
  apply Subtype.ext
  change (B).coordinatesOver emb ((p : J) • δ.val.1.inv) i j l = _
  rw [Algebra.smul_def, map_mul, Pi.mul_apply, GeometricChart.coordinatesOver_scalar,
    Matrix.diagonal_mul, map_natCast]
  change (p : PadicAlgCl p) * M δ⁻¹ i j l = _
  rw [cocharacterPoint_inverse hΦ B emb ha]
  by_cases hj : j = l
  · subst l
    rcases hb i j with he | he <;> simp [he, hp]
  · simp [Matrix.diagonal_apply_ne _ hj]

theorem BinaryPosition.rank [CharP k p] (P₀ : BinaryPosition T δ) (i : K →+* ℂ) :
    (testReduction T r₀ (MatrixBounds.scaledInverse (T := T) (δ := δ) h) i).rank = P₀.count i := by
  classical
  rw [← scaledInverse_rank (T := T) (δ := δ) r₀ h P₀.left P₀.right i]
  let η := P₀.left.val * δ * P₀.right.val
  have hη := MatrixBounds.translate (T := T) (δ := δ) h P₀.left P₀.right
  change ((red).mapMatrix (testEntries T i (MatrixBounds.scaledInverse (T := T) (δ := η) hη))).rank = _
  rw [scaledInverse_diag (T := T) (δ := η) hη P₀.diagonal P₀.binary i]
  have he (f : Fin n → geometricIntegers p) :
      (red).mapMatrix (Matrix.diagonal f) = Matrix.diagonal fun j => (red) (f j) := by
    apply Matrix.ext
    intro j l
    by_cases hj : j = l
    · subst l; simp
    · simp [Matrix.diagonal_apply_ne _ hj]
  rw [he, Matrix.rank_diagonal, BinaryPosition.count, exponentPositions, ← Fintype.card_subtype]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro j
  by_cases hj : labelledExponent hΦ P₀.weight i j = 1 <;> simp [hj, CharP.cast_eq_zero]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
