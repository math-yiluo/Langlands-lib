import Langlands.Correspondence.Laumon.StrictTargetTraitStructure

/-!
# The strict end ring is strictly henselian

For every field `k`, the geometric constants `endConstants k` form a separably closed field, and
the strict end ring `endStrictRing k` is a strictly henselian local ring. The constants are the
algebraic closure of `k` in the separable generic closure `endGenericClosure k`, which is
separably closed; the algebraic closure of a subfield in a separably closed field is separably
closed. The residue field of the strict end ring is identified with the constants by reduction
(`strictConstantsResidueEquiv`).
-/

noncomputable section

universe u

open IsLocalRing

namespace Langlands.Henniart.Laumon

/-- The algebraic closure of `F` in a separably closed extension `E` is separably closed: an
element of `E` separable over it is integral over it, hence algebraic over `F`, hence in it. -/
theorem isSepClosed_algebraicClosure (F E : Type*) [Field F] [Field E] [Algebra F E]
    [IsSepClosed E] : IsSepClosed (algebraicClosure F E) := by
  refine (IsSepClosed.separableClosure_eq_bot_iff (algebraicClosure F E) E).1 ?_
  refine eq_bot_iff.2 fun x hx => ?_
  have hA : IsIntegral (algebraicClosure F E) x :=
    (mem_separableClosure_iff.1 hx).isIntegral
  have hF : IsIntegral F x := isIntegral_trans (A := algebraicClosure F E) x hA
  exact IntermediateField.mem_bot.2 ⟨⟨x, hF⟩, rfl⟩

variable (k : Type u) [Field k]

/-- The geometric constants of the end trait form a separably closed field, for every field `k`:
they are the algebraic closure of `k` in the separably closed field `endGenericClosure k`. -/
theorem isSepClosed_endConstants : IsSepClosed (endConstants k) := by
  let _ := endClosureConstantAlgebra k
  have : IsSepClosed (endGenericClosure k) := IsSepClosure.sep_closed (endField k)
  exact isSepClosed_algebraicClosure k (endGenericClosure k)

/-- **The strict end ring is strictly henselian** for every field `k`: it is henselian, and its
residue field is identified by reduction with the separably closed field of constants. For finite
`k` this is the instance `isStrictlyHenselianLocalRing_endStrictRing`. -/
instance isStrictlyHenselianLocalRing_endStrictRing' :
    IsStrictlyHenselianLocalRing (endStrictRing k) :=
  { henselianLocalRing_endStrictRing k with
    isSepClosed_residueField := by
      let e : ResidueField (endStrictRing k) ≃+* endConstants k :=
        (Ideal.quotEquivOfEq (maximalIdeal_endStrictRing k)).trans
          (strictConstantsResidueEquiv k).symm
      have := isSepClosed_endConstants k
      exact IsSepClosed.of_ringEquiv e.symm }

end Langlands.Henniart.Laumon
