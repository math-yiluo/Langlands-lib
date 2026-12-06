import Langlands.Global.GeneralLinearResidualBlockSwapLocalIntegrals
import Langlands.Global.RankinSelberg.EqualEulerLocalSum
import Langlands.Representation.RankinSelberg.SpectralRescaling
import Langlands.Representation.Shahidi.BlockSwapSphericalPrincipalSeries

/-! # The finite-place spherical block-swap factors -/

noncomputable section

open MeasureTheory NumberField
open scoped BigOperators ENNReal NNReal

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEulerConvergence (two_le_residueCardinality)
open CuspidalPairFunctionalEquation (pairEulerPolynomial residueCardinality)
open CuspidalPairEisenstein.OpenCellExhaustion (mem_adicCompletionIntegers_iff_canonical)
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)
open GeneralLinear.ComplexSpherical (gindikinKarpelevichFactor)
open RankinSelberg (spectralPoint spectralShiftUnit)
open Shahidi

universe u

variable {F : Type u} [Field F] [NumberField F]

private local instance (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance (v : FinitePlace F) : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).localField
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v

private theorem completion_residueCardinality (v : FinitePlace F) :
    IsResidueCardinality (F := FiniteCompletion F v) (residueCardinality v) :=
  rfl

private def scalarCompacts (v : FinitePlace F) :
    TopologicalSpace.PositiveCompacts (FiniteCompletion F v) where
  carrier := v.adicCompletionIntegers F
  isCompact' := isCompact_adicCompletionIntegers F v
  interior_nonempty' := by
    have hopen : IsOpen (v.adicCompletionIntegers F : Set (FiniteCompletion F v)) :=
      Valued.isOpen_valuationSubring _
    rw [hopen.interior_eq]
    exact ⟨0, (v.adicCompletionIntegers F).zero_mem⟩

private def localScalarHaar (v : FinitePlace F) :
    HarmonicAnalysis.AdditiveHaarMeasure (FiniteCompletion F v) :=
  HarmonicAnalysis.normalizedAdditiveHaar _ (scalarCompacts v)

private theorem localScalarHaar_integers (v : FinitePlace F) :
    (localScalarHaar v).measure (v.adicCompletionIntegers F : Set (FiniteCompletion F v)) = 1 :=
  Measure.addHaarMeasure_self

private theorem localScalarHaar_integer (v : FinitePlace F) :
    (localScalarHaar v).measure ((ValuativeRel.valuation (FiniteCompletion F v)).integer :
      Set (FiniteCompletion F v)) = 1 := by
  rw [show ((ValuativeRel.valuation (FiniteCompletion F v)).integer :
      Set (FiniteCompletion F v)) = v.adicCompletionIntegers F by
    ext x
    exact (mem_adicCompletionIntegers_iff_canonical v x).symm]
  exact localScalarHaar_integers v

private theorem localBlockSwapMeasure_eq_product (r t : ℕ) (v : FinitePlace F) :
    localBlockSwapMeasure r t v = blockSwapMatrixMeasure (r + 1) (t + 1)
      (localScalarHaar v).measure := by
  let μ := RankinSelberg.rectangularMeasure (localScalarHaar v) (t + 1) (r + 1)
  let _ : μ.IsAddHaarMeasure :=
    RankinSelberg.rectangularMeasure_isAddHaar (localScalarHaar v) (t + 1) (r + 1)
  let I : Set (Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)) :=
    ↑(integralMatrices (CompletionPadic.padicField v) (t + 1) (r + 1))
  have hI : I = {X | ∀ i j, X i j ∈ v.adicCompletionIntegers F} := by
    ext X
    exact CuspidalPairEisenstein.OpenCellExhaustion.mem_integralMatrices_iff r t v X
  have hμ : μ I = 1 := by
    rw [hI]
    exact RankinSelberg.rectangularMeasure_entries_one (localScalarHaar v) (t + 1) (r + 1)
      _ (localScalarHaar_integers v)
  have h := Measure.isAddLeftInvariant_eq_smul (localBlockSwapMeasure r t v) μ
  have hc := congrArg (fun m : Measure _ => m I) h
  change localBlockSwapMeasure r t v I =
    (Measure.addHaarScalarFactor (localBlockSwapMeasure r t v) μ • μ) I at hc
  have hvolume : localBlockSwapMeasure r t v I = 1 :=
    localBlockSwapMeasure_integralMatrices r t v
  rw [hvolume, Measure.coe_nnreal_smul_apply, hμ, mul_one] at hc
  have hscalar : Measure.addHaarScalarFactor (localBlockSwapMeasure r t v) μ = 1 := by
    exact_mod_cast hc.symm
  change localBlockSwapMeasure r t v = μ
  rw [h, hscalar, one_smul]

variable {r t : ℕ}

/-- The left block is shifted by `q⁻ˢ`, and the right block is the inverse of the
Satake tuple of its dual. -/
def blockSwapShiftedTuple {q : ℕ} (hq : 1 < q) (α : Fin (r + 1) → ℂˣ)
    (β : Fin (t + 1) → ℂˣ) (s : ℂ) : Fin ((r + 1) + (t + 1)) → ℂˣ :=
  Fin.addCases (fun i => α i * spectralShiftUnit q hq s) (fun j => (β j)⁻¹)

theorem blockSwapShiftedTuple_crossRatio {q : ℕ} (hq : 1 < q)
    (α : Fin (r + 1) → ℂˣ) (β : Fin (t + 1) → ℂˣ) (s : ℂ)
    (i : Fin (r + 1)) (j : Fin (t + 1)) :
    ((blockSwapShiftedTuple hq α β s (i.castAdd (t + 1)) /
      blockSwapShiftedTuple hq α β s (j.natAdd (r + 1)) : ℂˣ) : ℂ) =
      (α i : ℂ) * β j * spectralPoint q s := by
  simp [blockSwapShiftedTuple, div_inv_eq_mul, mul_right_comm]

private theorem residueCardinality_gt_one (v : FinitePlace F) : 1 < residueCardinality v :=
  two_le_residueCardinality v

/-- The finite-place normalized Borel spherical kernel on the rectangular integration
domain, with the first block shifted by the spectral parameter. -/
def localBlockSwapSphericalSection (v : FinitePlace F) {π : (FiniteCompletion F v)ˣ}
    (hπ : FML.ord (FiniteCompletion F v) (π : FiniteCompletion F v) = 1)
    (α : Fin (r + 1) → ℂˣ) (β : Fin (t + 1) → ℂˣ) (s : ℂ)
    (X : Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)) : ℂ :=
  blockSwapSphericalSection (GeneralLinear.PositiveSpherical.isUniformizingElement_of_ord_eq_one hπ)
    (completion_residueCardinality v) (blockSwapShiftedTuple (residueCardinality_gt_one v) α β s) X

theorem localBlockSwapSphericalSection_add_integral (v : FinitePlace F)
    {π : (FiniteCompletion F v)ˣ} (hπ : FML.ord (FiniteCompletion F v) (π : FiniteCompletion F v) = 1)
    (α : Fin (r + 1) → ℂˣ) (β : Fin (t + 1) → ℂˣ) (s : ℂ)
    (X Y : Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v))
    (hY : ∀ i j, Y i j ∈ v.adicCompletionIntegers F) :
    localBlockSwapSphericalSection v hπ α β s (X + Y) =
      localBlockSwapSphericalSection v hπ α β s X :=
  blockSwapSphericalSection_add_integral _ _ _ X Y
    (fun i j => (mem_adicCompletionIntegers_iff_canonical v _).1 (hY i j))

theorem integrable_localBlockSwapSphericalSection (v : FinitePlace F)
    {π : (FiniteCompletion F v)ˣ} (hπ : FML.ord (FiniteCompletion F v) (π : FiniteCompletion F v) = 1)
    (α : Fin (r + 1) → ℂˣ) (β : Fin (t + 1) → ℂˣ) (s : ℂ)
    (hs : ∀ i j, ‖(α i : ℂ) * β j * spectralPoint (residueCardinality v) s‖ < 1) :
    Integrable (localBlockSwapSphericalSection v hπ α β s) (localBlockSwapMeasure r t v) := by
  rw [localBlockSwapMeasure_eq_product]
  refine integrable_blockSwapSphericalSection _ _ _ hπ _ fun i j => ?_
  rw [blockSwapShiftedTuple_crossRatio]
  exact hs i j

/-- The spherical block-swap integral equals the quotient of the unramified pair
factors defined by the two Satake multisets. -/
theorem integral_localBlockSwapSphericalSection (v : FinitePlace F)
    {π : (FiniteCompletion F v)ˣ} (hπ : FML.ord (FiniteCompletion F v) (π : FiniteCompletion F v) = 1)
    (α : Fin (r + 1) → ℂˣ) (β : Fin (t + 1) → ℂˣ) (s : ℂ)
    (hs : ∀ i j, ‖(α i : ℂ) * β j * spectralPoint (residueCardinality v) s‖ < 1) :
    ∫ X, localBlockSwapSphericalSection v hπ α β s X ∂localBlockSwapMeasure r t v =
      ((pairEulerPolynomial (Unramified.Eigenvalues.ofTuple α)
        (Unramified.Eigenvalues.ofTuple β)).eval (spectralPoint (residueCardinality v) s))⁻¹ /
      ((pairEulerPolynomial (Unramified.Eigenvalues.ofTuple α)
        (Unramified.Eigenvalues.ofTuple β)).eval (spectralPoint (residueCardinality v) (s + 1)))⁻¹ := by
  rw [localBlockSwapMeasure_eq_product]
  simp only [localBlockSwapSphericalSection]
  rw [integral_blockSwapSphericalSection _ _ _ hπ _ (localScalarHaar_integer v)
    (fun i j => by simpa only [blockSwapShiftedTuple_crossRatio] using hs i j)]
  simp only [blockSwapShiftedTuple_crossRatio, RankinSelbergGlobal.EqualEulerLocal.eval_pairEulerPolynomial_ofTuple]
  rw [inv_div_inv, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gindikinKarpelevichFactor, GeneralLinear.PositiveSpherical.residueUnit_val,
    RankinSelberg.spectralPoint_add (residueCardinality_gt_one v)]
  have hq : LocalField.residueCardinality (FiniteCompletion F v) = residueCardinality v :=
    (completion_residueCardinality v).symm
  simp only [hq, NNReal.coe_natCast, Complex.ofReal_natCast, spectralPoint,
    Complex.cpow_neg, Complex.cpow_one]
  congr 2
  ring

end Langlands.Global.GeneralLinearResidual
