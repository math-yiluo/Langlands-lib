import Langlands.AlgebraicGeometry.ClosedRationalPoints

/-! # Open immersions through which every rational point factors

Over an algebraically closed field, an open immersion into a scheme locally of finite type
through which every rational point factors is surjective; hence the target is connected when
the source is.
-/

universe u

open CategoryTheory AlgebraicGeometry Topology

noncomputable section

namespace Langlands.AlgebraicGeometry.ClosedRationalPoints

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- An open immersion into a scheme locally of finite type over an algebraically closed field,
through which every rational point factors, is surjective. -/
theorem surjective_of_isOpenImmersion_of_forall_rationalPoint {X Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Y.hom] (j : X ⟶ Y) [IsOpenImmersion j.left]
    (h : ∀ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y,
      ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, x ≫ j = y) :
    Function.Surjective j.left := by
  by_contra hns
  have hZc : IsClosed (Set.range j.left)ᶜ :=
    (IsOpenImmersion.isOpen_range j.left).isClosed_compl
  have hZ : ((Set.range j.left)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    exact fun h' => hns (Set.range_eq_univ.mp h')
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  obtain ⟨w, hwZ, hw⟩ := nonempty_inter_closedPoints hZ hZc.isLocallyClosed
  obtain ⟨y, hy⟩ := exists_rationalPoint_of_isClosed w hw
  obtain ⟨x, hx⟩ := h y
  apply hwZ
  rw [← hy, ← hx, Over.comp_left]
  exact ⟨x.left (IsLocalRing.closedPoint k), rfl⟩

/-- In the same situation, the target is connected when the source is. -/
theorem connectedSpace_of_isOpenImmersion_of_forall_rationalPoint
    {X Y : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Y.hom] (j : X ⟶ Y)
    [IsOpenImmersion j.left] [ConnectedSpace X.left]
    (h : ∀ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y,
      ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, x ≫ j = y) :
    ConnectedSpace Y.left :=
  (surjective_of_isOpenImmersion_of_forall_rationalPoint j h).connectedSpace j.left.continuous

end Langlands.AlgebraicGeometry.ClosedRationalPoints
