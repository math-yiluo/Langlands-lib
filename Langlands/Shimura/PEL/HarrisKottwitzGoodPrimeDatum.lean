import Langlands.Shimura.PEL.HarrisKottwitzGoodPrimeOrder

/-! # The Harris PEL datum from an integral chart -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.PrimeLocalIntegers
open AlgebraInvolution KottwitzUnramified KottwitzUnramified.PadicCharts
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

local instance (v : Langlands.Global.FinitePlace ℚ) : Algebra ℚ (v.adicCompletion ℚ) :=
  instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (p : ℕ) [Fact p.Prime]

local notation "Qp" => ℚ_[p]
local notation "Zp" => ℤ_[p]
local notation "Bp" => Qp ⊗[ℚ] A
local notation "v" => rationalPrimePlace p
local notation "Λ" => D.harrisOrderPadicLattice C p
local notation "O" => D.harrisOrderPrimeLocal C p
local notation "b" => D.harrisOrderRatBasis C
local notation "bDual" => D.harrisOrderRatDualBasis C

/-- The lattice is closed under multiplication when the chart is integral. -/
theorem harrisOrderPadicLattice_mul_mem
    (c : UnramifiedChart D.toSecondKindInvolution v n) (hc : c.isIntegralIn b)
    {x y : Bp} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    x * y ∈ Λ := by
  have h := D.mem_harrisOrderPadicLattice_iff_chart C p c hc
  apply (h _).2
  rw [_root_.map_mul]
  exact (integralMatrixOrder p F n).mul_mem ((h _).1 hx) ((h _).1 hy)

private theorem harrisOrderPadicLattice_le_of_finite
    (c : UnramifiedChart D.toSecondKindInvolution v n) (hc : c.isIntegralIn b)
    (S : Subalgebra Zp Bp)
    (hS : Λ ≤ S.toSubmodule) (hfg : S.toSubmodule.FG) :
    S.toSubmodule ≤ Λ := by
  let e := (padicMatrixChart c.charts).restrictScalars Zp
  let S' := S.map e.toAlgHom
  have h := D.mem_harrisOrderPadicLattice_iff_chart C p c hc
  have hS' : integralMatrixOrder p F n ≤ S' := by
    intro y hy
    refine ⟨e.symm y, hS ((h _).2 ?_), e.apply_symm_apply y⟩
    change e (e.symm y) ∈ integralMatrixOrder p F n
    rwa [e.apply_symm_apply]
  have hfg' : S'.toSubmodule.FG := hfg.map e.toLinearMap
  intro x hx
  exact (h x).2 (integralMatrixOrder_maximal p S' hS' hfg' ⟨x, hx, rfl⟩)

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (hc : c.isIntegralIn (D.harrisOrderRatBasis C))
    {T : Finset (Langlands.Global.FinitePlace F)}
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T : Set (Langlands.Global.FinitePlace F)).integer F))
    (hf : MvPolynomial.map ((T : Set (Langlands.Global.FinitePlace F)).integer F).toSubring.subtype
      f = D.integralBasisReflexDeterminant C)
    (hp : p ∉ primesBelow F T)

/-- The prime-local datum with the localized Harris order and completed Harris lattice.
The determinant is taken in the localized integral basis. -/
def harrisOrderPrimeLocalDatum (hunr : IsUnramifiedAt v F)
    (hdual : ∀ x : (v).adicCompletion ℚ ⊗[ℚ] A,
      (∀ i, ((b).baseChange ((v).adicCompletion ℚ)).repr x i ∈ (v).adicCompletionIntegers ℚ) ↔
      ∀ i, ((bDual).baseChange ((v).adicCompletion ℚ)).repr x i ∈ (v).adicCompletionIntegers ℚ) :
    HarrisKottwitzPrimeLocalDatum D C p where
  unramified := isUnramifiedMatrixProductAt_of_chart p c.charts hunr
  order := O
  rank := Module.finrank ℤ (D.harrisHodgePELIntegralOrder C)
  basis := D.harrisOrderPrimeLocalBasis C p
  span_order := D.harrisOrderPrimeLocal_span C p
  involution_mem := D.harrisOrderPrimeLocal_involution_mem C p
  lattice := Λ
  lattice_fg := D.harrisOrderPadicLattice_fg C p
  lattice_span := D.harrisOrderPadicLattice_span C p
  order_mul_mem_lattice := by
    intro a ha x hx
    refine harrisOrderPadicLattice_mul_mem D C p c hc ?_ hx
    rw [D.harrisOrderPadicLattice_eq_span_localOrder C p]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  lattice_selfDual := D.harrisOrderPadicLattice_selfDual C p hdual
  order_maximal := by
    intro S hS hfg x hx
    rw [← D.harrisOrderPadicLattice_eq_span_localOrder C p]
    apply harrisOrderPadicLattice_le_of_finite D C p c hc S ?_ hfg hx
    rw [D.harrisOrderPadicLattice_eq_span_localOrder C p, Submodule.span_le]
    rintro - ⟨a, ha, rfl⟩
    exact hS a ha
  determinant := MvPolynomial.map (integerToPrimeLocal F T p hp) f
  determinant_map := by
    rw [MvPolynomial.map_map]
    have hcomp : (primeLocalRingOfIntegersToField F p).comp (integerToPrimeLocal F T p hp) =
        ((T : Set (Langlands.Global.FinitePlace F)).integer F).toSubring.subtype :=
      RingHom.ext fun x => primeLocalRingOfIntegersToField_integerToPrimeLocal hp x
    rw [hcomp]
    refine hf.trans ?_
    simp only [integralBasisReflexDeterminant, harrisOrderPrimeLocalBasis_apply]

end Langlands.Shimura.CentralSimpleUnitaryData
