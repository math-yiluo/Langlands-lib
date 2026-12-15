import Langlands.Shimura.PEL.HarrisKottwitzTupleBounds
import Langlands.Shimura.PEL.HarrisKottwitzTraitTestClass
import Langlands.Shimura.Unitary.KottwitzSatakeExtensionCartan
import Langlands.Shimura.Unitary.KottwitzSatakeOrbital

/-! # Binary elementary divisors in the Harris test chart -/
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
set_option maxHeartbeats 1500000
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

/-- A diagonal cocharacter representative of a level double coset whose
labelled exponents are all zero or one. -/
structure BinaryPosition (δ : G) where
  left : H
  right : H
  weight : Cocharacter E n
  diagonal : IsCocharacterPoint hΦ B emb weight (left.val * δ * right.val)
  binary : ∀ i k, labelledExponent hΦ weight i k = 0 ∨ labelledExponent hΦ weight i k = 1

variable {T} {δ : T.ExtensionPoints}

theorem MatrixBounds.translate (h : MatrixBounds B T.extension δ) (k l : H) :
    MatrixBounds B T.extension (k.val * δ * l.val) := by
  change (pointTensorUnit δ).val ∈ R ∧ (p : J) • (pointTensorUnit δ⁻¹).val ∈ R at h
  change (pointTensorUnit (k.val * δ * l.val)).val ∈ R ∧
    (p : J) • (pointTensorUnit (k.val * δ * l.val)⁻¹).val ∈ R
  constructor
  · simp only [map_mul, Units.val_mul]
    exact mul_mem (mul_mem k.property.1 h.1) l.property.1
  · simp only [mul_inv_rev, map_mul, Units.val_mul]
    rw [← mul_smul_comm, ← smul_mul_assoc]
    exact mul_mem l.property.2 (mul_mem h.2 k.property.2)

theorem MatrixBounds.binary (h : MatrixBounds B T.extension δ)
    {a : Cocharacter E n} (ha : IsCocharacterPoint hΦ B emb a δ) (i : K →+* ℂ) (k : Fin n) :
    labelledExponent hΦ a i k = 0 ∨ labelledExponent hΦ a i k = 1 := by
  have hl := (mem_matrixOrder_iff B emb _).mp h.1 i k k
  change M δ i k k ∈ geometricIntegers p at hl
  rw [cocharacterPoint_coordinates hΦ B emb ha, Matrix.diagonal_apply_eq] at hl
  have hh := (mem_matrixOrder_iff B emb _).mp h.2 i k k
  rw [Algebra.smul_def, map_mul, Pi.mul_apply, GeometricChart.coordinatesOver_scalar,
    Matrix.diagonal_mul, map_natCast] at hh
  change (p : PadicAlgCl p) * M δ⁻¹ i k k ∈ geometricIntegers p at hh
  rw [cocharacterPoint_inverse hΦ B emb ha, Matrix.diagonal_apply_eq,
    ← zpow_one_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)] at hh
  have hlo := (geomPrime_zpow_mem_iff _).1 hl
  have hhi := (geomPrime_zpow_mem_iff _).1 hh
  omega

theorem MatrixBounds.position (h : MatrixBounds B T.extension δ) :
    Nonempty (BinaryPosition T δ) := by
  obtain ⟨I⟩ := (iwasawaExponentsExistence.{0,0,0,0} D.toSecondKindInvolution n hΦ hn p
    T.cmUnramified c θ B).2 _ T.extension
  obtain ⟨k, hk, l, hl, hdiag⟩ := extension_hasGeometricDiagonalization
    (C := B) (e := T.extension.embedding) hn δ
  obtain ⟨d, hd, ht⟩ := I.exists_cocharacter_rightTranslate rfl hdiag
  let x : H := ⟨k, hk⟩
  let y : H := ⟨l * d, mul_mem hl hd⟩
  let a := I.exponent (QuotientGroup.mk (k * δ * l))
  have he : IsCocharacterPoint hΦ B emb a (x.val * δ * y.val) := by
    change IsCocharacterPoint _ _ _ _ (k * δ * (l * d))
    rwa [← mul_assoc]
  exact ⟨⟨x, y, a, he, (h.translate (T := T) x y).binary (T := T) he⟩⟩

variable (P₀ : BinaryPosition T δ)

/-- The number of elementary divisors equal to the uniformizer at each label. -/
def BinaryPosition.count (P₀ : BinaryPosition T δ) (i : K →+* ℂ) : ℕ := (exponentPositions hΦ P₀.weight i).card

open private determinantExponent_conj from Langlands.Shimura.PEL.HarrisKottwitzPositionCocharacter

theorem BinaryPosition.detExponent (i : K →+* ℂ) :
    determinantExponent (E := E) (L := L) (τ₀ := τ₀) P₀.weight i = (P₀.count i : ℤ) := by
  unfold determinantExponent count exponentPositions
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro k _
  rcases P₀.binary i k with h | h <;> simp [h]

theorem BinaryPosition.minuscule (hc : ∀ i, P₀.count i = C.hodgeFunction i) :
    IsMinusculeExponent hΦ C.hodgeFunction P₀.weight := by
  refine ⟨?_, P₀.binary, hc⟩
  let i := C.distinguishedEmbedding
  have he := determinantExponent_conj (E := E) (L := L) (τ₀ := τ₀)
    P₀.weight i
  rw [P₀.detExponent, P₀.detExponent, hc, hc, ← Nat.cast_add, T.hodgeConjugate] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn) : (n : ℤ) ≠ 0) (he.symm.trans (mul_one _).symm)

theorem BinaryPosition.hodgeTranslate (hc : ∀ i, P₀.count i = C.hodgeFunction i) :
    HasHodgeTranslate T δ := by
  have hf := IsCocharacterPoint.frobenius_fixed hn T.extension.geometricFrobenius_pow_fixes P₀.diagonal
  obtain ⟨t, ht, hs⟩ := exists_minusculePoint hΦ T hn T.cmUnramified T.hodgeConjugate
    (P₀.minuscule hc) hf
  have ht' := IsCocharacterPoint.unique hn P₀.diagonal ht
  obtain ⟨u, v, huv⟩ := factor_of_phi_mem_support T hs
  rw [hasHodgeTranslate_iff]
  refine ⟨1, P₀.left⁻¹ * u, v * P₀.right⁻¹, ?_⟩
  simp only [map_one, inv_one, one_mul, mul_one, Subgroup.coe_mul, Subgroup.coe_inv]
  have he := ht'.trans huv
  calc
    _ = P₀.left.val⁻¹ * (P₀.left.val * δ * P₀.right.val) * P₀.right.val⁻¹ := by group
    _ = _ := by rw [he]; simp only [mul_assoc]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
