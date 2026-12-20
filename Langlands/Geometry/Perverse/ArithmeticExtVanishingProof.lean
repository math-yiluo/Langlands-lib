import Langlands.Geometry.Perverse.ArithmeticExtVanishing
import Langlands.Geometry.Perverse.WeilExtVanishingProof
import Langlands.Correspondence.Laumon.WeilRealizationFullyFaithfulProof
import Langlands.Correspondence.Laumon.WeilRealizationOperations

/-! # Arithmetic vanishing by faithfulness of Weil realization -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

theorem arithmeticExtVanishing : ArithmeticExtVanishingStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ ι
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let R := weilRealization k ℓ X
  have : R.Faithful := (weilRealizationFullyFaithful k ℓ X).2
  have vanish (v w : ℝ) (K M : Db ℓ X.left) (i : ℤ) (hK : ArithmeticWeightLE ι v X K)
      (hM : ArithmeticWeightGE ι w X M) (hgap : v + 1 < w + i) (f : K ⟶ M⟦i⟧) : f = 0 := by
    let s := (weilRealizationShiftIso ℓ X i).app M
    have hg := ((weilExtVanishing k ℓ X.left).2 (R.obj K) (R.obj M)).2 ι v w i hK hM hgap
    apply R.map_injective
    exact (cancel_mono s.hom).mp ((hg _).trans (hg _).symm)
  refine ⟨vanish, fun n ↦ ?_⟩
  intro v w hv A B _ _ _ _ hA hB
  exact vanish v w A B 1 hA.1 hB.2 (by simpa using hv)

end Langlands.Geometry.Perverse
