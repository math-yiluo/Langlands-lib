import Langlands.Representation.RealReductive.VermaLeadingCoordinate
import Langlands.Representation.RealReductive.HighestWeightTensorSpectrum
import Langlands.Algebra.HarishChandra.CartanVermaWord
import Batteries.Tactic.OpenPrivate

/-! # The polynomial basis of a Verma module in negative letters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra.SortedWeightBasis

open Module
open private exponentEquiv exponent_zero_of_not_negative sum_negativeLetters
  monomialRootWeight_eq_negativeSum from Langlands.Algebra.HarishChandra.CartanVermaWord

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {X : H}
  (B : SortedWeightBasis H X) (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)

local notation "K" => B.NegativeLetterIndex
local notation "d" => highestWeightVermaLieAction H X ν

/-- The basis of the Verma quotient indexed by unrestricted natural exponents
on the set of letters of negative real weight. -/
def negativeLetterBasis : Basis (K → ℕ) ℂ
    (UniversalEnvelopingAlgebra ℂ L ⧸ vermaIdeal H X (-ν)) :=
  (B.highestWeightVermaBasis hab ν).reindex (exponentEquiv B)

local notation "Z" => B.negativeLetterBasis hab ν

private theorem degree_negative (u : K → ℕ) :
    ∑ i, ((exponentEquiv B).symm u).val i = ∑ i, u i := by
  have he := sum_negativeLetters B ((exponentEquiv B).symm u).val
    (exponent_zero_of_not_negative B ((exponentEquiv B).symm u))
  rw [← he]
  exact Finset.sum_congr rfl fun i _ => congrFun ((exponentEquiv B).apply_symm_apply u) i

private theorem negative_add_single (u v : K → ℕ) (i : Fin B.n) :
    ((exponentEquiv B).symm v).val = ((exponentEquiv B).symm u).val + Pi.single i 1 ↔
      ∃ k : K, k.val = i ∧ v = u + Pi.single k 1 := by
  have hv (a : K → ℕ) (k : K) : ((exponentEquiv B).symm a).val k.val = a k :=
    congrFun ((exponentEquiv B).apply_symm_apply a) k
  constructor
  · intro he
    have hi : realWeight B.w X i < 0 := ((exponentEquiv B).symm v).property i (by simp [he])
    refine ⟨⟨i, hi⟩, rfl, ?_⟩
    funext j
    rw [← hv v j, he, Pi.add_apply, hv]
    simp [Pi.single_apply, Subtype.ext_iff]
  · rintro ⟨k, rfl, he⟩
    funext j
    by_cases hj : realWeight B.w X j < 0
    · let r : K := ⟨j, hj⟩
      change ((exponentEquiv B).symm v).val r.val = _
      rw [hv, Pi.add_apply, show ((exponentEquiv B).symm u).val j = _ from hv u r, he]
      simp [Pi.single_apply, r, Subtype.ext_iff]
    · have hne : j ≠ k.val := fun h => hj (h.symm ▸ k.property)
      rw [Pi.add_apply, exponent_zero_of_not_negative B _ _ hj,
        exponent_zero_of_not_negative B _ _ hj, Pi.single_eq_of_ne hne, add_zero]

/-- The support of the degree-raising action of a basis letter. -/
theorem negativeLetterBasis_action (u v : K → ℕ) (i : Fin B.n)
    (hlt : (∑ j, u j) < ∑ j, v j) :
    (Z).coord v (d (B.b i) ((Z) u)) ≠ 0 ↔
      ∃ k : K, k.val = i ∧ v = u + Pi.single k 1 := by
  rw [negativeLetterBasis, Basis.reindex_apply, Basis.coord_apply, Basis.repr_reindex_apply,
    ← Basis.coord_apply, ← B.negative_add_single]
  have he := B.vermaCoordinate_action hab ν ((exponentEquiv B).symm u) ((exponentEquiv B).symm v) i
    (by rwa [B.degree_negative, B.degree_negative])
  change (B.highestWeightVermaBasis hab ν).coord ((exponentEquiv B).symm v)
    (highestWeightVermaAction H X ν (UniversalEnvelopingAlgebra.ι ℂ (B.b i))
      (B.highestWeightVermaBasis hab ν ((exponentEquiv B).symm u))) ≠ 0 ↔ _
  rw [he]
  split <;> simp_all

/-- Weight of a monomial as a sum over just the negative letters. -/
theorem negativeLetterBasis_weight (u : K → ℕ) (Y : H) :
    d (Y : L) ((Z) u) = (ν Y + ∑ k : K, (u k : ℂ) * B.w k.val Y) • (Z) u := by
  rw [negativeLetterBasis, Basis.reindex_apply]
  have he := B.highestWeightVermaBasis_weight hab ν Y ((exponentEquiv B).symm u)
  rw [monomialRootWeight_eq_negativeSum B, Equiv.apply_symm_apply] at he
  exact he

end Langlands.Algebra.HarishChandra.SortedWeightBasis
