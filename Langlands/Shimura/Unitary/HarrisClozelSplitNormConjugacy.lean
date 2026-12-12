import Langlands.Shimura.Unitary.HarrisClozelRegularNormEmbeddings
import Langlands.Shimura.Unitary.HarrisClozelSplitUnitaryPoints

/-! # Unitary conjugates of split local twisted norms -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

open AlgebraInvolution FiniteUnitary

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (v : Langlands.Global.FinitePlace E) (hv : IsSplitPlace E F v)

local notation "R" => FiniteCompletion E v
local notation "B" => (R ⊗[E] A)
local notation "τ" => D.involution.baseChange R
local notation "w" => (placeAbove F v).val

omit [IsCMField F] in
/-- The unit with coordinates `(1, y₂)` in the two split local factors. -/
def splitPlaceNormConjugator (y : Bˣ) : Bˣ :=
  let e := splitFactorPoints (A := A) v w hv
  e.symm (1, (e y).2)

/-- In the split local factors, conjugation by `(1, y₂)` carries the twisted norm of
`y` into the graph of the map between the factors induced by the inverse involution. -/
theorem splitPlaceNormConjugator_mem_unitary (y : Bˣ) :
    (splitPlaceNormConjugator v hv y)⁻¹ * (τ).twistedNorm y *
      splitPlaceNormConjugator v hv y ∈ (τ).unitary := by
  let e := splitFactorPoints (A := A) v w hv
  let φ := divisionLocalInvolution D w
  let x := splitPlaceNormConjugator v hv y
  let z := x⁻¹ * (τ).twistedNorm y * x
  have hx : e x = (1, (e y).2) := e.apply_symm_apply _
  have ht (t : Bˣ) : e ((τ).inverseUnits t) = (φ (e t).2, φ.symm (e t).1) :=
    Prod.ext (splitFactorPoints_involution_fst D v w hv t)
      (splitFactorPoints_involution_snd D v w hv t)
  have hz : e z = ((e y).1 * φ (e y).2, φ.symm (e y).1 * (e y).2) := by
    change e (x⁻¹ * (y * (τ).inverseUnits y) * x) = _
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_inv, hx, ht]
    ext <;> simp [mul_assoc]
  have hfixed : (τ).inverseUnits z = z := by
    apply e.injective
    rw [ht, hz]
    exact Prod.ext (by simp) (by simp)
  have hunit : (τ).units z = z⁻¹ := by
    have h := congrArg (fun t : Bˣ => t⁻¹) hfixed
    simpa [AlgebraInvolution.inverseUnits] using h
  have h_one : z * (τ).units z = 1 := by rw [hunit, mul_inv_cancel]
  exact ((τ).mem_unitary_iff z).mpr (congrArg Units.val h_one)

variable [Algebra.IsCentral F A] (δ : Aˣ)
  [Fact (IsRegular F A (D.involution.twistedNorm δ))]

include hv in
/-- The completed centralizer of the regular norm admits a unitary embedding at a split place. -/
theorem hasRegularNormUnitaryEmbeddingAt_split :
    HasRegularNormUnitaryEmbeddingAt D.toSecondKindInvolution δ R := by
  let y := baseChangeUnit (k := E) R δ
  apply hasRegularNormUnitaryEmbeddingAt_of_unitaryConj D.toSecondKindInvolution δ R
    (splitPlaceNormConjugator v hv y)
  rw [← twistedNorm_baseChange]
  exact splitPlaceNormConjugator_mem_unitary D v hv y

end Langlands.Shimura.HarrisClozel
