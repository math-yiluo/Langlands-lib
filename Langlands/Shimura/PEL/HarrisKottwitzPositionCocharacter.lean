import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualCount
import Langlands.Shimura.Unitary.KottwitzIwasawaProof
import Langlands.Shimura.Unitary.KottwitzSplitChartExtensionLevel

/-! # Determinant coinvariants of the translated Hodge position -/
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

namespace Langlands.Shimura.PEL.KottwitzPointCount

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
open private norm_det_integralLevel norm_multiplier_integralLevel hodgePositions_card from
  Langlands.Shimura.Unitary.KottwitzMinusculeSupport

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

/-- The determinant exponent of an Iwasawa cocharacter at a CM label. -/
def determinantExponent (a : Cocharacter E n) (i : K →+* ℂ) : ℤ :=
  ∑ k, labelledExponent hΦ a i k

local notation "d" => determinantExponent (L := L) (τ₀ := τ₀) (E := E) (K := K)

private theorem determinantExponent_conj (a : Cocharacter E n) (i : K →+* ℂ) :
    d a i + d a (ComplexEmbedding.conjugate i) = (n : ℤ) * a.1 := by
  unfold determinantExponent
  simp only [labelledExponent_conj, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (∑ k : Fin n, labelledExponent hΦ a i k.rev) = ∑ k, labelledExponent hΦ a i k from
    Equiv.sum_comp Fin.revPerm (labelledExponent hΦ a i)]
  abel

private theorem level_det (k : T.extensionSubgroup) (i : K →+* ℂ) :
    ν (M k.val i).det = 1 := by
  ext
  rw [PadicAlgCl.valuation_coe, norm_det_integralLevel B emb k.property, NNReal.coe_one]

private theorem level_multiplier (k : T.extensionSubgroup) :
    ν (emb (μ k.val : J)) = 1 := by
  ext
  rw [PadicAlgCl.valuation_coe, norm_multiplier_integralLevel B emb hn k.property, NNReal.coe_one]

private theorem representative_det (i : K →+* ℂ) :
    (M T.representative i).det = (p : PadicAlgCl p) ^ C.hodgeFunction i := by
  have hi : C.hodgeFunction i ≤ n := by have := T.hodgeConjugate i; omega
  calc
    _ = (p : PadicAlgCl p) ^ (hodgePositions (n := n) C.hodgeFunction i).card := by
      rw [T.representative_spec.2, Matrix.det_diagonal, ← Finset.prod_const, hodgePositions,
        Finset.prod_filter]
      exact Finset.prod_congr rfl fun k _ => by by_cases hk : k.val < C.hodgeFunction i <;> simp [hk]
    _ = _ := by rw [hodgePositions_card C.hodgeFunction i hi]

private theorem point_det (y : G) : ∃ a : Cocharacter E n, ∀ i : K →+* ℂ,
    ν (M y i).det = ν ((p : PadicAlgCl p) ^ d a i) := by
  obtain ⟨I⟩ := (iwasawaExponentsExistence.{0,0,0,0} D.toSecondKindInvolution n hΦ hn p
    T.cmUnramified c θ B).2 _ T.extension
  let a := I.exponent (QuotientGroup.mk y)
  obtain ⟨t, u, ht, hu, he⟩ := (I.exponent_spec (QuotientGroup.mk y) a).mp rfl
  obtain ⟨htri,hdiag⟩ := cocharacter_mul_upper_diagonal B emb hΦ ht hu
  let k : T.extensionSubgroup := ⟨(t * u)⁻¹ * y, QuotientGroup.eq.mp he.symm⟩
  have hy : y = t * u * k.val := (mul_inv_cancel_left _ _).symm
  refine ⟨a, fun i => ?_⟩
  rw [hy, pointMatrices_mul, Matrix.det_mul, map_mul, level_det, mul_one,
    Matrix.det_of_isUpperTriangular (htri i)]
  simp only [hdiag, determinantExponent]
  have hp := (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : PadicAlgCl p) ≠ 0)
  suffices ∀ s : Finset (Fin n), ∏ k ∈ s, (p : PadicAlgCl p) ^ labelledExponent hΦ a i k =
      (p : PadicAlgCl p) ^ ∑ k ∈ s, labelledExponent hΦ a i k by rw [this]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, zpow_add₀ hp]

private theorem twist_det (y : G) (i : K →+* ℂ) :
    ν (M (T.twist y) i).det = ν (M y (ρ i)).det := by
  have h : M y (ρ i) = (geometricFrobenius p).toRingEquiv.toRingHom.mapMatrix (M (T.twist y) i) := by
    ext k l
    exact pointMatrices_frobeniusPerm B T hn y i k l
  rw [h, ← RingHom.map_det]
  exact (padicAlgCl_valuation_algEquiv p (geometricFrobenius p) _).symm

private theorem twist_multiplier (y : G) :
    ν (emb (μ (T.twist y) : J)) = ν (emb (μ y : J)) := by
  change ν (T.extension.embedding (T.extension.frobenius (μ y : J))) = _
  rw [T.extension.arithmetic]
  exact padicAlgCl_valuation_algEquiv p (geometricFrobenius p).symm _

variable {T} {Dat : HarrisKottwitzPrimeLocalDatum D C p} {δ : T.ExtensionPoints}

/-- The determinant and multiplier coinvariants follow from the unshifted coset. -/
theorem cocharacter_of_test_coset (y : G) (k l : T.extensionSubgroup)
    (he : y⁻¹ * δ * T.twist y = k.val * T.representative * l.val) :
    HasVirtualCocharacter T.extension B C.hodgeFunction δ := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at he
  constructor
  · have h := congrArg (fun z : G => ν (emb (μ z : J))) he
    simp only [map_mul, Units.val_mul, level_multiplier, one_mul, mul_one,
      T.representative_spec.1, twist_multiplier] at h
    rw [mul_comm] at h
    exact mul_left_cancel₀ (show ν (emb (μ y : J)) ≠ 0 by simp) h
  obtain ⟨a, ha⟩ := point_det T y
  refine ⟨-a.1, fun i => -d a i, fun i => ?_, fun i => ?_⟩
  · rw [← neg_add, determinantExponent_conj, mul_neg]
  · have h := congrArg (fun z : G => ν (M z i).det) he
    simp only [pointMatrices_mul, Matrix.det_mul, map_mul, twist_det, level_det,
      representative_det, ha, one_mul, mul_one] at h
    have hp := (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : PadicAlgCl p) ≠ 0)
    apply mul_right_cancel₀ (show ν ((p : PadicAlgCl p) ^ d a (ρ i)) ≠ 0 from ((Valuation.ne_zero_iff ν).mpr (zpow_ne_zero _ hp)))
    rw [h, ← map_mul, ← map_mul, ← zpow_add₀ hp,
      show (C.hodgeFunction i : ℤ) + -d a (ρ i) - -d a i + d a (ρ i) =
        d a i + (C.hodgeFunction i : ℤ) by abel, zpow_add₀ hp, zpow_natCast]

theorem VirtualCountPosition.cocharacter (h : VirtualCountPosition T Dat δ) :
    HasVirtualCocharacter T.extension B C.hodgeFunction δ := by
  obtain ⟨y, k, l, he, _⟩ := h
  exact cocharacter_of_test_coset y k l he

theorem VirtualCountPosition.lattice (h : VirtualCountPosition T Dat δ) :
    HasVirtualLattice (D := D) T.extension δ := by
  obtain ⟨y, k, l, _, _, _, _, hf, hs, _, _, hi, _⟩ := h
  exact ⟨_, hf, hs, hi⟩

end Langlands.Shimura.PEL.KottwitzPointCount
