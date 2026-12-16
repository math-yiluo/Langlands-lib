import Langlands.Shimura.PEL.HarrisKottwitzShiftedTest
import Langlands.Shimura.PEL.HarrisKottwitzReferenceShift

/-! # Recovering the integral data from the shifted Harris test -/

open NumberField Langlands.Global.AdelicFunctoriality

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple
open KottwitzLocal KottwitzUnramified KottwitzDual
open scoped KottwitzLocal TensorProduct

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open private norm_det_integralLevel det_binary_diagonal same_prime_zpow_of_norm_eq from
  Langlands.Shimura.Unitary.KottwitzMinusculeSupport
open private representative_det from Langlands.Shimura.PEL.HarrisKottwitzPositionCocharacter

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)

local notation "J" => T.extension.field.Carrier
local notation "B" => T.geometric
local notation "emb" => T.extension.embedding.restrictScalars ℚ
local notation "M" => pointMatrices B emb
local notation "Λ" => periodReference T.extension Dat
local notation "F" => AlgebraInvolution.changeCoefficients (A := A)
  (T.extension.frobenius.toAlgHom.restrictScalars ℚ)

variable {δ : T.ExtensionPoints}

/-- The test order detects both bounds before any arithmetic twist. -/
theorem MatrixBounds.of_twist_iterate (s : ℕ)
    (h : MatrixBounds B T.extension ((T.twist)^[s] δ)) : MatrixBounds B T.extension δ := by
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [Function.iterate_succ_apply'] at h
    apply ih
    constructor
    · exact (frobenius_mem_testOrder T _).mp h.1
    · apply (frobenius_mem_testOrder T _).mp
      rw [coefficient_smul, map_natCast]
      exact h.2

/-- The level factors leave the determinant norm unchanged at every CM label. -/
theorem BinaryPosition.count_of_test_coset (P : BinaryPosition T δ)
    (h : ∃ k l : T.extensionSubgroup, δ = k.val * T.representative * l.val)
    (i : K →+* ℂ) : P.count i = C.hodgeFunction i := by
  obtain ⟨k, l, hkl⟩ := h
  have hd : ‖(M (P.left.val * δ * P.right.val) i).det‖ = ‖(M T.representative i).det‖ := by
    simp only [pointMatrices_mul, Matrix.det_mul, norm_mul,
      norm_det_integralLevel B emb P.left.property, norm_det_integralLevel B emb P.right.property,
      one_mul, mul_one]
    rw [hkl]
    simp only [pointMatrices_mul, Matrix.det_mul, norm_mul, norm_det_integralLevel B emb k.property,
      norm_det_integralLevel B emb l.property, one_mul, mul_one]
  rw [cocharacterPoint_coordinates _ B emb P.diagonal, det_binary_diagonal _ (P.binary i),
    representative_det T i, ← zpow_natCast, ← zpow_natCast] at hd
  unfold BinaryPosition.count exponentPositions
  exact_mod_cast same_prime_zpow_of_norm_eq hd

/-- The two right multipliers give the lattice inclusions for virtual Frobenius. -/
theorem MatrixBounds.reference_inclusions (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (he : c.level = Kp.level.subgroup) (h : MatrixBounds B T.extension δ)
    (x : J ⊗[ℚ] A) (hx : x ∈ Λ) :
    (p : J) • virtualPhi T.extension δ x ∈ Λ ∧ ∃ y ∈ Λ, virtualPhi T.extension δ y = x := by
  change δ.val.1.val ∈ testOrder T ∧ (p : J) • δ.val.1.inv ∈ testOrder T at h
  rw [← periodRightOrder_eq T Kp he] at h
  change δ.val.1.val ∈ periodRightOrder T.extension Dat ∧
    (p : J) • δ.val.1.inv ∈ periodRightOrder T.extension Dat at h
  constructor
  · change (p : J) • (F x * δ.val.1.inv) ∈ Λ
    rw [← mul_smul_comm]
    exact h.2 _ (periodFrob_reference T.extension x hx)
  · obtain ⟨y, hy⟩ := referenceFrob_surjective T Dat ⟨x * δ.val.1.val, h.1 x hx⟩
    have hy' : F y.val = x * δ.val.1.val := congrArg Subtype.val hy
    refine ⟨y.val, y.property, ?_⟩
    change F y.val * δ.val.1.inv = x
    rw [hy', mul_assoc, δ.val.1.val_inv, mul_one]

/-- The local test supplies the binary position and both integral bounds. -/
theorem shiftedTest : ShiftedTestStatement := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D L _ _ _ _ _ τ₀ C p _ Dat c θ j T δ s Kp he h
  have hr : MatrixBounds T.geometric T.extension T.representative := by
    apply phi_orders T (g := T.representative)
    exact (phi_mem_support_iff T).mpr ⟨1, by simp⟩
  have hs : MatrixBounds T.geometric T.extension ((T.twist)^[s] δ) := by
    obtain ⟨k, l, hkl⟩ := h
    rw [hkl]
    exact hr.translate (T := T) k l
  have hδ := MatrixBounds.of_twist_iterate T s (δ := δ) hs
  obtain ⟨P⟩ := MatrixBounds.position (T := T) (δ := (T.twist)^[s] δ) hs
  exact ⟨hδ, hs, ⟨P, P.count_of_test_coset T h⟩, hδ.reference_inclusions T Kp he⟩

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
