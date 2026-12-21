import Langlands.Endoscopy.Global.QuasiSplitAuxiliary
import Langlands.Stabilization.Geometric.ProperTransfers

/-! # Auxiliary data in the induction on derived dimension

Arthur's stabilization proceeds by induction on the dimension of the derived group. This file
states the two dimension facts for a realization `G'` of a global endoscopic datum and for
its auxiliary group `G̃'`, and derives from them the order condition
`GlobalKGroup.Smaller` and the equality case used by the proper terms. -/

noncomputable section

open CategoryTheory
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

namespace Realization

/-- A realization `G'` of a global endoscopic datum of `G` has derived dimension at most that
of each component of `G`; in the case of equality `G'` is isomorphic to the quasi-split inner
form `G*` of `G`. -/
def DerivedDimensionStatement : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D) (j : S.G.Index),
    R.group.derivedDimension ≤ (S.G.component j).derivedDimension ∧
    (R.group.derivedDimension = (S.G.component j).derivedDimension →
      Nonempty (S.twist.star.G ≅ R.group.G))

namespace QuasiSplitAuxiliary

/-- The auxiliary group `G̃'` has the derived dimension of `G'`: the projection restricts to
an isogeny of derived groups. -/
def DerivedDimensionStatement : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D) (A : R.QuasiSplitAuxiliary) (i : A.H.Index),
    (A.H.component i).derivedDimension = R.group.derivedDimension

variable {S : Setting F} {D : S.Datum} {R : Realization D} (A : R.QuasiSplitAuxiliary)

/-- The base `G'` is quasi-split as a multiple group. -/
theorem base_isQuasiSplit : A.base.toMultipleGroup.IsQuasiSplit :=
  ⟨Classical.choice A.base.nonempty, A.quasiSplit_base _⟩

/-- `G̃'` is quasi-split as a multiple group. -/
theorem isQuasiSplit : A.H.toMultipleGroup.IsQuasiSplit :=
  ⟨A.index, A.quasiSplit A.index⟩

/-- In the case of equal derived dimension, the base is isomorphic to the quasi-split inner
form of `G`. -/
theorem innerAtEquality (hR : Realization.DerivedDimensionStatement (F := F))
    (hA : DerivedDimensionStatement (F := F)) (i : A.H.Index) (j : S.G.Index)
    (h : (A.H.component i).derivedDimension = (S.G.component j).derivedDimension) :
    ∃ (t : GlobalQuasiSplitTwist S.G) (k : A.base.Index),
      Nonempty (t.star.G ≅ (A.base.component k).G) := by
  rw [hA S D R A i] at h
  obtain ⟨e⟩ := (hR S D R j).2 h
  exact ⟨S.twist, Classical.choice A.base.nonempty, ⟨e ≪≫ (A.baseIso _).symm⟩⟩

/-- `G̃'` precedes `G` in the induction order, unless `G` is quasi-split and `G'` is
isomorphic to `G* = G`. -/
theorem smaller (hR : Realization.DerivedDimensionStatement (F := F))
    (hA : DerivedDimensionStatement (F := F))
    (hproper : S.G.toMultipleGroup.IsQuasiSplit → IsEmpty (S.twist.star.G ≅ R.group.G)) :
    A.H.Smaller S.G := by
  intro i j
  rw [hA S D R A i]
  rcases (hR S D R j).1.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, A.isQuasiSplit, fun hq => ?_⟩
    obtain ⟨e⟩ := (hR S D R j).2 heq
    exact (hproper hq).false e

end QuasiSplitAuxiliary
end Realization
end Langlands.Endoscopy.Global
