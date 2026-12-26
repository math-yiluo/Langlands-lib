import WeilConjectures.WeilSheaf.TateTwistCohomology
import WeilConjectures.WeilSheaf.TraceFunctionTensor
import WeilConjectures.WeilSheaf.TraceTriangleAdditivity
import WeilConjectures.WeilSheaf.TraceFunctionOps
import WeilConjectures.ZetaFunction.TraceFormula

/-! # Traces of finite sums with codimension shifts and Tate twists -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj ZeroObject
namespace Langlands.Endoscopy.Weighted.WeilTrace

set_option maxHeartbeats 1600000
universe u
variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- The contribution in codimension `r`, with shift `[-2r]` and twist `(-r)`. -/
def term (r : ℕ) (K : WeilComplex k ℓ X) : WeilComplex k ℓ X :=
  ((WeilComplex.tateTwist k ℓ X (-(r : ℤ))).obj K)⟦-(2 * (r : ℤ))⟧

variable (n : ℕ) (y : (X ↘ Spec (.of k)).fieldPoints (FiniteField.galoisExtension k n))

theorem trace_term (r : ℕ) (K : WeilComplex k ℓ X) :
    (term r K).traceFunction n y = ((Nat.card k : PadicAlgCl ℓ) ^ n) ^ r * K.traceFunction n y := by
  rw [term, WeilComplex.traceFunction_shift, Int.negOnePow_neg, Int.negOnePow_two_mul,
    Units.val_one, one_zsmul, WeilComplex.tateTwist, WeilComplex.traceFunction_tensorLisse,
    WeilSheaf.traceFunction_eq_of_iso (WeilSheaf.tateTwistSheafIso k ℓ X (-(r : ℤ))),
    WeilSheaf.traceFunction_constantTwist, WeilSheaf.traceFunction_adicConstant, mul_one,
    WeilSheaf.cyclotomicUnit_zpow_eq, neg_neg, zpow_natCast, ← pow_mul, Nat.mul_comm r, pow_mul]

variable {ι : Type*}

/-- An iterated biproduct, starting from the zero object. -/
def sumList (K : ι → WeilComplex k ℓ X) (l : List ι) : WeilComplex k ℓ X :=
  l.foldr (fun i L => K i ⊞ L) 0

theorem trace_sumList (K : ι → WeilComplex k ℓ X) (l : List ι) :
    (sumList K l).traceFunction n y = (l.map fun i => (K i).traceFunction n y).sum := by
  induction l with
  | nil =>
    have h := WeilComplex.traceFunction_eq_add_of_distTriang _
      (contractible_distinguished (0 : WeilComplex k ℓ X)) n y
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  | cons i l ih =>
    have h := WeilComplex.traceFunction_eq_add_of_distTriang _
      (binaryBiproductTriangle_distinguished (K i) (sumList K l)) n y
    change (K i ⊞ sumList K l).traceFunction n y =
      (K i).traceFunction n y + (sumList K l).traceFunction n y at h
    rw [ih] at h
    exact h

/-- Sum indexed by the full finite parameter type, retaining all multiplicities. -/
def twistedSum [Fintype ι] (r : ι → ℕ) (K : ι → WeilComplex k ℓ X) : WeilComplex k ℓ X :=
  sumList (fun i => term (r i) (K i)) Finset.univ.toList

theorem trace_twistedSum [Fintype ι] (r : ι → ℕ) (K : ι → WeilComplex k ℓ X) :
    (twistedSum r K).traceFunction n y =
      ∑ i, ((Nat.card k : PadicAlgCl ℓ) ^ n) ^ r i * (K i).traceFunction n y := by
  rw [twistedSum, trace_sumList, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun i _ => trace_term n y (r i) (K i)

end Langlands.Endoscopy.Weighted.WeilTrace
