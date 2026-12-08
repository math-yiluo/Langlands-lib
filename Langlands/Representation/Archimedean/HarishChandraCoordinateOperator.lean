import Langlands.Algebra.SymmetrizedPolynomialWords
import Langlands.Analysis.WordCoordinateOperator
import Langlands.Representation.Archimedean.HarishChandraSymmetrizedPolynomial
import Langlands.Representation.Archimedean.LeftRegularCoordinateField

/-! # The symmetrized conormal operator in smooth coordinates -/

noncomputable section

open Function Langlands.Algebra Langlands.Analysis Module
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "𝔟" => Module.finBasis ℝ 𝔤
local notation "ι𝔤" => Fin (finrank ℝ 𝔤)
local notation "order" => (Nat.factorial (finrank ℝ 𝔤) * 2)

/-- The homogeneous word combination giving symmetrization of the conormal polynomial. -/
def harishChandraSymmetrizedWords (hG : IsHarishChandraClass (G := G) I) :
    MonoidAlgebra ℂ (FreeMonoid ι𝔤) :=
  symmetrizedPolynomialWords (harishChandraTransverseCovectorPolynomial I hG)

private theorem length_harishChandraSymmetrizedWords (hG : IsHarishChandraClass (G := G) I)
    (w : FreeMonoid ι𝔤) (hw : w ∈ (harishChandraSymmetrizedWords I hG).coeff.support) :
    w.length = order :=
  length_of_mem_symmetrizedPolynomialWords_support
    (harishChandraTransverseCovectorPolynomial_isHomogeneous I hG) hw

private def envelopingWord : FreeMonoid ι𝔤 →* 𝔘 :=
  FreeMonoid.lift fun i ↦ UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (𝔟) i)

/-- Evaluation at the Lie generators gives the symmetrized enveloping element. -/
theorem lift_harishChandraSymmetrizedWords (hG : IsHarishChandraClass (G := G) I) :
    MonoidAlgebra.lift ℂ 𝔘 _ (envelopingWord (G := G) I) (harishChandraSymmetrizedWords I hG) =
      harishChandraSymmetrizedPolynomial I hG :=
  lift_symmetrizedPolynomialWords _ (harishChandraTransverseCovectorPolynomial I hG)

variable {d : ℕ}
local notation "F" => EuclideanSpace ℝ (Fin d)
private abbrev leftRegularBasisFields (e : OpenPartialHomeomorph F G) :
    ι𝔤 → F → F :=
  fun i ↦ coordinateLeftRegularField I e ((𝔟) i)

/-- The symmetrized conormal operator in a Euclidean chart. -/
def harishChandraCoordinateOperator (e : OpenPartialHomeomorph F G)
    (hG : IsHarishChandraClass (G := G) I) :
    CoordinateScalarOperator F d order :=
  wordCoordinateOperator (d := d) (leftRegularBasisFields I e)
    (harishChandraSymmetrizedWords I hG) order

/-- The principal symbol is the conormal polynomial evaluated on the chart directions. -/
theorem harishChandraCoordinateOperator_principalSymbol (e : OpenPartialHomeomorph F G)
    (hG : IsHarishChandraClass (G := G) I) (p : F) (ξ : F →L[ℝ] ℝ) :
    (harishChandraCoordinateOperator (d := d) I e hG).principalSymbol p ξ =
      (MvPolynomial.eval (fun i ↦ ξ (coordinateLeftRegularField I e ((𝔟) i) p))
        (harishChandraTransverseCovectorPolynomial I hG) : ℂ) := by
  change (wordCoordinateOperator (d := d) (leftRegularBasisFields I e)
    (harishChandraSymmetrizedWords I hG) order).principalSymbol p ξ = _
  rw [wordCoordinateOperator_principalSymbol (leftRegularBasisFields I e) _
    (length_harishChandraSymmetrizedWords I hG) p ξ]
  exact wordSymbolEvaluation_symmetrizedPolynomialWords _ _

/-- The chart coefficients are smooth on the chart domain. -/
theorem contDiffOn_harishChandraCoordinateOperator (e : OpenPartialHomeomorph F G)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    (hG : IsHarishChandraClass (G := G) I) (k : Fin (order + 1)) (W : Fin k.val → Fin d) :
    ContDiffOn ℝ ∞ ((harishChandraCoordinateOperator (d := d) I e hG).coefficient k W)
      e.source :=
  contDiffOn_wordCoordinateOperator (d := d) (V := leftRegularBasisFields I e) e.open_source
    (fun i : ι𝔤 ↦ contDiffOn_coordinateLeftRegularField I e he hs ((𝔟) i)) _ k W

variable [I.Boundaryless]

/-- The coordinate action agrees pointwise on smooth tests with the left enveloping action. -/
theorem harishChandraCoordinateOperator_action (e : OpenPartialHomeomorph F G)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target) (hG : IsHarishChandraClass (G := G) I)
    (f : ManifoldTestFunction I G) {p : F} (hp : p ∈ e.source) :
    (harishChandraCoordinateOperator (d := d) I e hG).action ((f : G → ℂ) ∘ e) p =
      (leftRegularTestEnvelopingAction I (harishChandraSymmetrizedPolynomial I hG) f : G → ℂ)
        (e p) := by
  let P := harishChandraSymmetrizedWords I hG
  let test (w : List ι𝔤) : ManifoldTestFunction I G :=
    leftRegularTestEnvelopingAction I (envelopingWord I (FreeMonoid.ofList w)) f
  let A (w : List ι𝔤) (x : F) := (test w : G → ℂ) (e x)
  have hA0 (x : F) (_ : x ∈ e.source) : A [] x = ((f : G → ℂ) ∘ e) x := by
    simp only [A, test, FreeMonoid.ofList_nil, map_one]
    rfl
  have hAs (i : ι𝔤) (w : List ι𝔤) (x : F) (hx : x ∈ e.source) :
      A (i :: w) x = fderiv ℝ (A w) x (leftRegularBasisFields I e i x) := by
    have htest : test (i :: w) = leftRegularTestDerivative I ((𝔟) i) (test w) := by
      simp only [test, FreeMonoid.ofList_cons, map_mul, envelopingWord, FreeMonoid.lift_eval_of,
        Module.End.mul_apply, leftRegularTestEnvelopingAction_ι_tmul, one_smul]
    simpa only [A, htest, leftRegularTestDerivative_apply, leftRegularBasisFields, Function.comp_def] using
      leftRegularDirectionalValue_coordinate I e he hs ((𝔟) i) (test w).contMDiff hx
  have hu : ContDiffOn ℝ ∞ ((f : G → ℂ) ∘ e) e.source :=
    contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn he)
  change (wordCoordinateOperator (d := d) (leftRegularBasisFields I e) P order).action
    ((f : G → ℂ) ∘ e) p = _
  rw [wordCoordinateOperator_action e.open_source
    (fun i ↦ contDiffOn_coordinateLeftRegularField I e he hs ((𝔟) i)) hu A hA0 hAs P
    (fun w hw ↦ (length_harishChandraSymmetrizedWords I hG w hw).le) hp]
  rw [← lift_harishChandraSymmetrizedWords I hG, MonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    A, test, FreeMonoid.ofList_toList, P]

end Langlands.Archimedean
