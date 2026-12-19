import Langlands.Covering.KazhdanPatterson.KPTraceStarReciprocity

/-! # The field sign at a real place -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open KTheory NumberField
open scoped Classical
open private signEquiv twoRoots from Langlands.Covering.KazhdanPatterson.KPTraceQuadraticProduct
open private quadratic_complex from Langlands.Covering.KazhdanPatterson.KPTraceStarReciprocity

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The sign of a real number, extended by `1` at zero. -/
def kpTraceRealSign (x : ℝ) : ℤˣ := if x < 0 then -1 else 1

theorem kpTraceQuadraticSign_real (a b : Kˣ) {v : InfinitePlace K} (hv : v.IsReal) :
    kpTraceQuadraticSign a b (.inr v) =
      if (v.embedding a).re < 0 then kpTraceRealSign (v.embedding b).re else 1 := by
  apply (signEquiv K).injective
  rw [kpTraceQuadraticSign, MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Units.ext
  refine (congrArg (fun z : rootsOfUnity 2 K => (z.val : K))
    (infinitePlaceSteinbergSymbol_algebraMap (twoRoots K) v a b)).trans ?_
  change ((infiniteHilbertSymbol (twoRoots K) v a b : Kˣ) : K) =
    (((if (v.embedding a).re < 0 then kpTraceRealSign (v.embedding b).re else 1 : ℤˣ) : ℤ) : K)
  rw [coe_infiniteHilbertSymbol_of_isReal _ hv, ← InfinitePlace.embedding_of_isReal_apply hv,
    ← InfinitePlace.embedding_of_isReal_apply hv]
  simp only [Complex.ofReal_re, kpTraceRealSign]
  split_ifs <;> simp_all

/-- The real factor of the reciprocal sign, indexed by negative real conjugates. -/
theorem kpTraceFieldSign_real (a d : Lˣ) (R : Kˣ) {v : InfinitePlace K} (hv : v.IsReal) :
    kpTraceFieldSign a d R (.inr v) =
      (∏ w : InfinitePlace L with w.comap (algebraMap K L) = v ∧
        w.IsReal ∧ (w.embedding a).re < 0, kpTraceRealSign (w.embedding d).re) *
      kpTraceRealSign (v.embedding R).re := by
  let p := fun w : InfinitePlace L => w.comap (algebraMap K L) = v
  let j : Subtype p → NumberFieldPlace L := fun w => .inr w.val
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (Sum.inr.inj h)
  have he : {w : NumberFieldPlace L | kpTracePlaceBelow K w = .inr v} = Set.range j := by
    ext w
    constructor
    · rintro hw
      cases w with
      | inl w => cases (show Sum.inl (w.under (𝓞 K)) = (Sum.inr v : NumberFieldPlace K) from hw)
      | inr w => exact ⟨⟨w, Sum.inr.inj hw⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact congrArg Sum.inr w.property
  have hp : ∀ w, w ∈ Finset.univ.filter p ↔ p w := by simp
  rw [kpTraceFieldSign, he, finprod_mem_range hj, finprod_eq_prod_of_fintype,
    kpTraceQuadraticSign_real _ _ hv, ite_eq_left (by simp)]
  congr 1
  change (∏ w : Subtype p, kpTraceQuadraticSign a d (.inr w.val)) = _
  rw [← Finset.prod_subtype _ hp (fun w => kpTraceQuadraticSign a d (.inr w))]
  simp only [p, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro w _
  by_cases hw : w.IsReal
  · simp [hw, kpTraceQuadraticSign_real _ _ hw, ite_and]
  · simp [hw, quadratic_complex _ _ (InfinitePlace.not_isReal_iff_isComplex.mp hw)]

end Langlands.KazhdanPatterson
