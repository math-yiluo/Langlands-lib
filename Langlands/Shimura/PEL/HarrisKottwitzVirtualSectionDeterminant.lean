import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualOccurrence
import Langlands.Shimura.Unitary.HarrisCMCentralFrameWeight
import Langlands.Global.RealTensorSplitting

/-! # Determinant on the selected CM section -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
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
    [Ring A] [Algebra E A] [Algebra K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open scoped TensorProduct
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified

private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
variable (U : FrobeniusExtension.{0} p r)
local notation "J" => U.field.Carrier
local notation "emb" => U.embedding.restrictScalars ℚ

variable {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)

/-- Product of the geometric determinants over the factors extending the
chosen embedding of the imaginary quadratic field. -/
def sectionDeterminant (Φ : (E →+* ℝ) → (K →+* ℂ)) (δ : D.rationalInvolution.Points J) :
    PadicAlgCl p := ∏ τ, (pointMatrices B emb δ (Φ τ)).det

local notation "Φ" => harrisCMSection E (algebraMap L K) τ₀
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L K) τ₀

private theorem sum_coboundary (θ : ℂ →+* PadicAlgCl p) (he : Even (Module.finrank ℚ E * n))
    (m : ℤ) (d : (K →+* ℂ) → ℤ)
    (hd : ∀ i, d i + d (ComplexEmbedding.conjugate i) = n * m) :
    ∃ z : ℤ, (frobeniusPerm L p θ τ₀ = τ₀ → z = 0) ∧
      ∑ τ, d (frobeniusPerm K p θ (Φ τ)) = ∑ τ, d (Φ τ) + 2 * z := by
  let G := frobeniusCMPerm hΦ θ
  let g := CMPerm.base G
  have hf (τ : E →+* ℝ) : frobeniusPerm K p θ (Φ τ) =
      cmFactorEmbedding Φ (g τ, xor true (CMPerm.crosses G τ)) := by
    simpa only [pow_one, cmFactorEmbedding, ite_true] using
      (frobeniusCMPerm_pow_apply_eq_iff hΦ θ 1 (τ, true)
        (g τ, xor true (CMPerm.crosses G τ))).mp (by
          rw [pow_one]; exact CMPerm.apply_eq G τ true)
  have hc (τ : E →+* ℝ) : CMPerm.crosses G τ = false ↔ frobeniusPerm L p θ τ₀ = τ₀ := by
    simpa only [pow_one] using harrisCM_frobeniusCrosses_eq_false
      (E := E) (F := K) (τ₀ := τ₀) θ 1 τ
  have hr : ∑ τ, d (Φ (g τ)) = ∑ τ, d (Φ τ) := Equiv.sum_comp g (fun τ => d (Φ τ))
  by_cases h : frobeniusPerm L p θ τ₀ = τ₀
  · refine ⟨0, fun _ => rfl, ?_⟩
    rw [mul_zero, add_zero, ← hr]
    exact Finset.sum_congr rfl fun τ _ => by rw [hf, (hc τ).mpr h]; rfl
  obtain ⟨k, hk⟩ := he
  refine ⟨k * m - ∑ τ, d (Φ τ), fun H => (h H).elim, ?_⟩
  have H (τ : E →+* ℝ) : d (frobeniusPerm K p θ (Φ τ)) = n * m - d (Φ (g τ)) := by
    have ht : CMPerm.crosses G τ = true := Bool.eq_true_of_not_eq_false (mt (hc τ).mp h)
    rw [hf, ht, eq_sub_iff_add_eq, add_comm]
    exact hd (Φ (g τ))
  have hcard : Fintype.card (E →+* ℝ) = Module.finrank ℚ E :=
    (Fintype.card_congr (TotallyReal.realComplexEmbeddings E)).trans
      (NumberField.Embeddings.card E ℂ)
  simp only [H, Finset.sum_sub_distrib, hr, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hk' : (Module.finrank ℚ E : ℤ) * n = (k : ℤ) + k := by exact_mod_cast hk
  rw [← mul_assoc, hk']
  ring

local notation "ν" => (PadicAlgCl.valued p).v

/-- In even degree the section determinant has the Hodge valuation modulo
two. The correction term vanishes when Frobenius fixes the section. -/
theorem HasVirtualCocharacter.sectionDeterminant_valuation
    {nfun : (K →+* ℂ) → ℕ} {δ : D.rationalInvolution.Points J}
    (h : HasVirtualCocharacter U B nfun δ) (he : Even (Module.finrank ℚ E * n)) :
    ∃ z : ℤ, (frobeniusPerm L p θ τ₀ = τ₀ → z = 0) ∧
      ν (sectionDeterminant U B Φ δ) = ν ((p : PadicAlgCl p) ^ ((∑ τ, (nfun (Φ τ) : ℤ)) + 2*z)) := by
  classical
  obtain ⟨_, m, d, hd, hv⟩ := h
  obtain ⟨z, hz, hs⟩ := sum_coboundary (E := E) (τ₀ := τ₀) θ he m d hd
  refine ⟨z, hz, ?_⟩
  let f := fun τ => (nfun (Φ τ) : ℤ) + d (frobeniusPerm K p θ (Φ τ)) - d (Φ τ)
  have hsum : ∑ τ, f τ = (∑ τ, (nfun (Φ τ) : ℤ)) + 2*z := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]; ring
  have hp := (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : PadicAlgCl p) ≠ 0)
  rw [sectionDeterminant, ← hsum]
  suffices ∀ s : Finset (E →+* ℝ), ν (∏ τ ∈ s, (pointMatrices B emb δ (Φ τ)).det) =
      ν ((p : PadicAlgCl p) ^ ∑ τ ∈ s, f τ) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ hp,
      map_mul, map_mul, hv, ih]

end Langlands.Shimura.PEL.KottwitzPointCount
