import Langlands.Shimura.PEL.HarrisKottwitzBinaryPosition
import Langlands.Shimura.PEL.HarrisKottwitzMarkingShift

/-! # Forward shifts of crystalline conjugators at a prescribed position -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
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

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L K) τ₀
local notation "hn" => (Nat.zero_lt_one.trans D.rank_gt_one)

/-- The exact test double coset of a binary position with the prescribed counts. -/
theorem BinaryPosition.test_coset {T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j}
    {δ : T.ExtensionPoints} (P₀ : BinaryPosition T δ) (hc : ∀ i, P₀.count i = C.hodgeFunction i) :
    ∃ k l : T.extensionSubgroup, δ = k.val * T.representative * l.val := by
  have hf := IsCocharacterPoint.frobenius_fixed hn T.extension.geometricFrobenius_pow_fixes P₀.diagonal
  obtain ⟨t, ht, hs⟩ := exists_minusculePoint hΦ T hn T.cmUnramified T.hodgeConjugate
    (P₀.minuscule hc) hf
  obtain ⟨u, v, huv⟩ := factor_of_phi_mem_support T hs
  have he := (IsCocharacterPoint.unique hn P₀.diagonal ht).trans huv
  refine ⟨P₀.left⁻¹ * u, v * P₀.right⁻¹, ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  calc
    _ = P₀.left.val⁻¹ * (P₀.left.val * δ * P₀.right.val) * P₀.right.val⁻¹ := by group
    _ = _ := by rw [he]; simp only [mul_assoc]

/-- Move a conjugator forward by the specified number of Frobenius steps. -/
def markingForward (δ y : T.ExtensionPoints) (s : ℕ) : T.ExtensionPoints :=
  (fun z => δ * T.twist z)^[s] y

omit [IsScalarTower E K A] [Module.Finite ℚ A] [IsCMField K] in
theorem markingBack_forward (δ y : T.ExtensionPoints) (s : ℕ) :
    (markingBack c T δ)^[s] (markingForward T δ y s) = y := by
  have hi : Function.LeftInverse (markingBack c T δ) (fun z => δ * T.twist z) :=
    markingBack_of_step c T δ
  exact hi.iterate s y

/-- The shifted conjugator has the required position, while its backward shift
returns the conjugator used for the integral lattice. -/
theorem markingForward_position {δ y δ' : T.ExtensionPoints} (s : ℕ)
    (hy : y⁻¹ * δ * T.twist y = δ') (P₀ : BinaryPosition T ((T.twist)^[s] δ'))
    (hc : ∀ i, P₀.count i = C.hodgeFunction i) :
    let z := markingForward T δ y s
    ∃ k l : T.extensionSubgroup, z⁻¹ * δ * T.twist z = k.val * T.representative * l.val := by
  dsimp only
  rw [← twist_iterate_markingBack c T δ (markingForward T δ y s) s, markingBack_forward, hy]
  exact P₀.test_coset hc

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
