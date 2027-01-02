import Langlands.Stabilization.Descent.UnitaryMultiplicity
import Langlands.Stabilization.Descent.UnitaryEllipticityProof
import Langlands.Stabilization.Descent.UnitaryCentralizerProof
import Langlands.Stabilization.Descent.UnitaryRationalFibreProof
import Langlands.Stabilization.Descent.UnitaryProfileProof

/-! # The weight and representative of the unitary identity in VII.8.4 -/

namespace Langlands.Stabilization.Descent

open Filter Global

/-- Choose the base in its own double class and retain all representatives of other classes. -/
private theorem DescentPlaces.Represents.withBase {F : Type} [Field F] [NumberField F]
    {P : DescentPlaces F} {V : Finset (Place F)} {R : Finset P.D.Y} (hR : P.Represents V R)
    (hb : P.D.base ∈ P.outside V) :
    ∃ R₁, P.Represents V R₁ ∧ P.D.base ∈ R₁ ∧ ∀ y : P.D.Y,
      P.D.doubleClass y ≠ P.D.doubleClass P.D.base → (y ∈ R₁ ↔ y ∈ R) := by
  classical
  let b := P.D.base
  let f := P.D.doubleClass
  let R₁ := insert b (R.filter fun y => f y ≠ f b)
  have mem (y : P.D.Y) : y ∈ R₁ ↔ y = b ∨ y ∈ R ∧ f y ≠ f b := by
    simp only [R₁, Finset.mem_insert, Finset.mem_filter]
  have sub : (↑R₁ : Set P.D.Y) ⊆ P.outside V := by
    intro y hy
    rcases (mem y).mp hy with rfl | ⟨hr, -⟩
    · exact hb
    · exact hR.1 hr
  refine ⟨R₁, ⟨sub, fun y hy => ⟨y, sub hy, rfl⟩, ?_, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
  · intro y hy z hz e
    rcases (mem y).mp hy with rfl | ⟨hry, ny⟩ <;>
      rcases (mem z).mp hz with rfl | ⟨hrz, nz⟩
    · rfl
    · exact (nz e.symm).elim
    · exact (ny e).elim
    · exact hR.2.injOn hry hrz e
  · intro c hc
    obtain ⟨y, hy, he⟩ := hR.2.surjOn hc
    by_cases e : f y = f b
    · exact ⟨b, Finset.mem_insert_self _ _, e.symm.trans he⟩
    · exact ⟨y, (mem y).mpr (.inr ⟨hy, e⟩), he⟩
  · intro y hy
    have ne : y ≠ b := fun e => hy (congrArg f e)
    exact (mem y).trans ⟨fun h => (h.resolve_left ne).1, fun h => .inr ⟨h, hy⟩⟩

open scoped CategoryTheory.MonObj in
/-- The normalized weight of the ordinary identity class is one, with the base available
as its representative for all sufficiently large sets of places. -/
theorem unitaryMultiplicity : UnitaryMultiplicityStatement := by
  classical
  intro C F x p hx hp M B H n k
  have hn : n = 1 := by
    unfold n
    rw [(unitaryEllipticity C F x p hx hp M B H).2.1]
    exact Nat.card_unique
  have hk : k = 1 := by
    unfold k
    rw [C.stablePoints_eq_full, Subgroup.subgroupOf_self, Subgroup.index_top]
  refine ⟨hn, hk, ?_⟩
  intro U hU P
  have ret := C.returns_iff_doubleClass C.inclusion C.geomStable_eq_full
  filter_upwards [(unitaryProfile C U hU).2.2] with V hV
  intro R hR E
  -- The profile supplies a witness. Injectivity controls every return, even
  -- when the definition of E imposes no profile condition.
  obtain ⟨d, ⟨hd, -⟩, -⟩ := hV.2.1 R hR
  have hE : Nat.card E = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨d, hd⟩, ?_⟩
    rintro ⟨y, hy⟩
    exact Subtype.ext (Subtype.ext (hR.2.injOn y.property d.property
      (((ret y.val).mp hy).trans ((ret d.val).mp hd).symm)))
  refine ⟨hE, by rw [hE, hk, hn, one_mul], ?_, ?_⟩
  · intro a
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hE, hn, hk,
      Nat.cast_one, inv_one, one_mul, one_nsmul, one_mul]
  · obtain ⟨R₁, hR₁, hb, keep⟩ := hR.withBase hV.1.1
    exact ⟨R₁, hR₁, hb, fun y hy => keep y (mt (ret y).mpr hy)⟩

end Langlands.Stabilization.Descent
