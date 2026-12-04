import Langlands.GroupScheme.Absolute.RationalPointClosureSolvable
import Langlands.GroupScheme.IntegralModel.OrderedCellPullback
import Langlands.GroupScheme.Torus.TorsionDetermination.FieldPointLift

/-! # Closed factor coordinates inside an ordered open cell -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.IntegralModel

open RelativeRoot

section Field

variable {k : Type u} [Field k] {n : ℕ}
    {G : GroupScheme (Spec (CommRingCat.of k))}
    {A B : Fin n → GroupScheme (Spec (CommRingCat.of k))}

/-- In an ordered open cell, the closure of the product of closed factor subgroups
meets the cell only at points whose coordinates lie in those subgroups. -/
theorem mem_ranges_of_orderedPoints_mem_closure
    (φ : ∀ i, A i ⟶ G) (ψ : ∀ i, B i ⟶ A i) (hψ : ∀ i, IsClosedSubgroup (ψ i))
    (hopen : IsOpenImmersion (orderedMultiplication φ).left)
    (y : ∀ i, rationalPoints (A i))
    (hy : orderedPoints φ y ∈ rationalPointClosure G (Set.range
      (fun z : ∀ i, rationalPoints (B i) =>
        orderedPoints φ (fun i => rationalPoints.map (ψ i) (z i))))) (j : Fin n) :
    y j ∈ (rationalPoints.map (ψ j)).range := by
  let cell := orderedMultiplication φ
  let coord := (Pi.π A j).hom.hom
  let C : Set (∏ᶜ A).X.left := coord.left ⁻¹' Set.range (ψ j).hom.hom.left
  have : IsOpenImmersion cell.left := hopen
  have : IsClosedImmersion (ψ j).hom.hom.left := hψ j
  have hC : IsClosed C := (ψ j).hom.hom.left.isClosedEmbedding.isClosed_range.preimage
    coord.left.continuous
  let point (w : ∀ i, rationalPoints (A i)) : rationalPoints (∏ᶜ A) :=
    (finiteProductPointsEquiv A _).symm w
  have hloc (w : ∀ i, rationalPoints (A i)) :
      cell.left ((point w).left (IsLocalRing.closedPoint k)) =
        (orderedPoints φ w).left (IsLocalRing.closedPoint k) := by
    exact congrArg (fun p : rationalPoints G => p.left (IsLocalRing.closedPoint k))
      (finiteProductPointsEquiv_symm_orderedMultiplication φ w)
  have hproj (w : ∀ i, rationalPoints (A i)) :
      coord.left ((point w).left (IsLocalRing.closedPoint k)) =
        (w j).left (IsLocalRing.closedPoint k) := by
    exact congrArg (fun p : rationalPoints (A j) => p.left (IsLocalRing.closedPoint k))
      (finiteProductPointsEquiv_symm_π A _ w j)
  have hsubset : rationalPointImage G (Set.range
      (fun z : ∀ i, rationalPoints (B i) =>
        orderedPoints φ (fun i => rationalPoints.map (ψ i) (z i)))) ⊆ cell.left '' C := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    let w (i : Fin n) := rationalPoints.map (ψ i) (z i)
    refine ⟨(point w).left (IsLocalRing.closedPoint k), ?_, hloc w⟩
    change coord.left ((point w).left (IsLocalRing.closedPoint k)) ∈ Set.range (ψ j).hom.hom.left
    rw [hproj w]
    exact ⟨(z j).left (IsLocalRing.closedPoint k), rfl⟩
  have hc : (point y).left (IsLocalRing.closedPoint k) ∈ cell.left ⁻¹' closure (cell.left '' C) := by
    change cell.left ((point y).left (IsLocalRing.closedPoint k)) ∈ closure (cell.left '' C)
    rw [hloc y]
    exact closure_mono hsubset hy
  have h := cell.left.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hc
  rw [Set.preimage_image_eq _ cell.left.isOpenEmbedding.injective, hC.closure_eq] at h
  change coord.left ((point y).left (IsLocalRing.closedPoint k)) ∈ Set.range (ψ j).hom.hom.left at h
  rw [hproj y] at h
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := TorsionDetermination.exists_lift_of_mem_range
    (ψ j).hom.hom.left (y j).left hp
  refine ⟨Over.homMk q ?_, ?_⟩
  · rw [← Over.w (ψ j).hom.hom, ← Category.assoc, hq, Over.w]
  · ext1
    exact hq

end Field

section SpecialFibre

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {n : ℕ} {G : GroupScheme (Spec (CommRingCat.of K))}
    {A : Fin n → GroupScheme (Spec (CommRingCat.of K))}
    {N : ∀ i, IntegralModel R K (A i)} {M : IntegralModel R K G}
    {inc : ∀ i, A i ⟶ G}

/-- An ordered open cell induces an ordered open cell on the special fibres. -/
theorem isOpenImmersion_orderedMultiplication_specialFibre
    (φ : ∀ i, (N i).Hom M (inc i))
    (h : IsOpenImmersion (orderedMultiplication fun i => (φ i).hom).left) :
    IsOpenImmersion (orderedMultiplication fun i => (φ i).specialFibreMap).left := by
  let cell := orderedMultiplication fun i => (φ i).hom
  let b := residueBaseMap R
  let e := finiteProductBaseChangeIso b (fun i => (N i).group)
  have : IsOpenImmersion cell.left := h
  have : IsOpenImmersion ((Over.pullback b).map cell).left :=
    specialFibre_pullback_map_isOpenImmersion M cell
  have he := orderedMultiplication_baseChange b (fun i => (φ i).hom)
  change e.hom ≫ orderedMultiplication (fun i => (φ i).specialFibreMap) =
    (Over.pullback b).map cell at he
  have he' : orderedMultiplication (fun i => (φ i).specialFibreMap) =
      e.inv ≫ (Over.pullback b).map cell := by
    rw [← he, Iso.inv_hom_id_assoc]
  have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
  rw [he']
  change IsOpenImmersion (e.inv.left ≫ ((Over.pullback b).map cell).left)
  infer_instance

/-- Reduction of an ordered product gives the ordered product of the reductions. -/
theorem reduction_orderedPoints
    (φ : ∀ i, (N i).Hom M (inc i)) (y : ∀ i, (N i).integralSections) :
    M.reduction (orderedPoints (fun i => (φ i).hom) y) =
      orderedPoints (fun i => (φ i).specialFibreMap) (fun i => (N i).reduction (y i)) := by
  unfold orderedPoints
  rw [map_list_prod, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  exact (φ i).reduction_naturality (y i)

end SpecialFibre

end Langlands.GroupScheme.IntegralModel
