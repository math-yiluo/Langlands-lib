import Langlands.Endoscopy.Weighted.DiagramArcs
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.Torus.CharacterFinite

/-! # Realizing the fixed-center lattices as split subtori -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Module Classical
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard GMFamily LogGerm Characters

universe t
variable {K : Type t} [Field K] {I J : Type} [Fintype I] [Fintype J]
  {Γ : Type*} [Group Γ] {D : BasedDatum.{0,0,0}} {σ : Γ →* D.datum.Aut}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (e : V ≃ₗ[ℝ] RealCocharacters D) {M : Set D.I} (b : Basis I ℤ (lattice e σ M))
  (C : ShiftCoordinates K I) {A : CommGroupScheme (Spec (CommRingCat.of K))}
  (hA : IsSplitTorus A.toGrp) (r : D.X ≃+ characterLattice A)

namespace Characters

set_option synthInstance.maxHeartbeats 80000 in
/-- Restriction of the absolute characters, in a basis of their image lattice. -/
def centerPull : characterLattice A →+ characterLattice C.T where
  toFun χ := C.coord.symm (b.repr.toAddEquiv (image e σ M (r.symm χ)))
  map_zero' := by
    rw [map_zero r.symm, image, map_zero (restrict e σ M).rangeRestrict,
      map_zero b.repr.toAddEquiv]
    exact map_zero C.coord.symm
  map_add' χ ψ := by
    unfold image
    rw [map_add r.symm, map_add (restrict e σ M).rangeRestrict, map_add b.repr.toAddEquiv]
    exact map_add C.coord.symm _ _

/-- The corresponding homomorphism of split tori. -/
def centerMap : C.T.toGrp ⟶ A.toGrp :=
  CommGroupScheme.groupHom (hA.homOfCharacterMap (centerPull e b C r))

omit [Fintype I] in
theorem centerMap_pull (x : D.X) :
    C.coord (characterLattice.comapHom (centerMap e b C hA r) (r x)) =
      (b.repr (image e σ M x) : I → ℤ) := by
  change C.coord (hA.homOfCharacterMap (centerPull e b C r) ≫ r x) = _
  rw [IsSplitTorus.homOfCharacterMap_comp]
  simp [centerPull]

theorem centerMap_surjective :
    Function.Surjective (characterLattice.comapHom (centerMap e b C hA r)) := by
  intro χ
  obtain ⟨x, hx⟩ := (restrict e σ M).surjective_rangeRestrict
    (b.repr.symm (Finsupp.equivFunOnFinite.symm (C.coord χ)))
  refine ⟨r x, C.coord.injective ?_⟩
  rw [centerMap_pull, image, hx, b.repr.apply_symm_apply]
  exact Finsupp.equivFunOnFinite.apply_symm_apply _

theorem centerMap_closed : IsClosedImmersion (centerMap e b C hA r).hom.hom.left :=
  C.split.isClosedImmersion_of_surjective_characterPullback hA _
    (centerMap_surjective e b C hA r)

omit [Fintype I] in
theorem centerMap_zero (i : D.I) (hi : i ∈ M) :
    characterLattice.comapHom (centerMap e b C hA r) (r (D.datum.root i)) = 0 := by
  have hz : image e σ M (D.datum.root i) = 0 := by
    apply Subtype.ext
    apply ext_inner_right ℝ
    intro v
    rw [inner_image, Submodule.coe_zero, inner_zero_left]
    exact (show v.val.val ∈ fixedFlat e σ M from v.property).1 _ ⟨i, hi, rfl⟩
  apply C.coord.injective
  rw [centerMap_pull, hz, map_zero C.coord]
  exact congrArg DFunLike.coe (map_zero b.repr.toAddEquiv)

omit [Fintype I] in
theorem centerMap_fixed (g : Γ) (τ : A ⟶ A)
    (ht : ∀ x, τ ≫ r x = r ((σ g).weightEquiv x)) :
    centerMap e b C hA r ≫ CommGroupScheme.groupHom τ = centerMap e b C hA r := by
  suffices (Additive.ofMul (centerMap e b C hA r) : C.T ⟶ A) ≫ τ =
      Additive.ofMul (centerMap e b C hA r) from congrArg Additive.toMul this
  apply hA.hom_ext_of_characters
  intro χ
  obtain ⟨x, rfl⟩ := r.surjective χ
  refine (Category.assoc (Additive.ofMul (centerMap e b C hA r) : C.T ⟶ A) τ (r x)).trans ?_
  refine (congrArg (characterLattice.comapHom (centerMap e b C hA r)) (ht x)).trans ?_
  apply C.coord.injective
  change C.coord (characterLattice.comapHom (centerMap e b C hA r) (r ((σ g).weightEquiv x))) =
    C.coord (characterLattice.comapHom (centerMap e b C hA r) (r x))
  rw [centerMap_pull, centerMap_pull]
  have he : image e σ M ((σ g).weightEquiv x) = image e σ M x := by
    apply Subtype.ext
    apply ext_inner_right ℝ
    intro v
    rw [inner_image, inner_image]
    exact v.val.property.2 g (ratMap D.X x)
  rw [he]

attribute [-instance] Fintype.decidablePiFintype

/-- The actual adjoint roots of the center, in coordinates, are exactly the
nonzero labels used in the logarithmic arrangement. -/
theorem centerMap_roots (h : InvariantCut σ M) (hr : IsRootSet (relativeRoots e σ Set.univ))
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (i : A.toGrp ⟶ G)
    (hi : roots i = Set.range (fun j => r (D.datum.root j))) (χ : characterLattice C.T) :
    χ ∈ roots (centerMap e b C hA r ≫ i) ↔ C.coord χ ∈ (h.rootCoordinates e b hr).characters := by
  let := Fintype.ofFinite D.I
  rw [h.characters_eq e b hr, Finset.mem_erase]
  rw [show centerMap e b C hA r = CommGroupScheme.groupHom
    (Additive.ofMul (centerMap e b C hA r) : C.T ⟶ A) from rfl,
    mem_roots_comp_iff hA C.split, hi]
  constructor
  · rintro ⟨hne, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨C.coord.map_ne_zero_iff.mpr hne,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (centerMap_pull e b C hA r _).symm⟩⟩
  · rintro ⟨hne, hm⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    exact ⟨C.coord.map_ne_zero_iff.mp hne, _, ⟨j, rfl⟩,
      C.coord.injective ((centerMap_pull e b C hA r _).trans hj)⟩

end Characters

namespace Diagram
variable {Γ' : Type*} [Group Γ'] {D' E X Y : BasedDatum.{0,0,0}}
  (T : DiagramTorusMaps D D' E X Y) {σ' : Γ' →* D'.datum.Aut}
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  (e' : V' ≃ₗ[ℝ] RealCocharacters D') {M' : Set D'.I}
  (hk : ∀ x, image e' σ' M' x = 0 ↔ image e σ M (T.pull x) = 0)
  (c : Basis J ℤ (lattice e' σ' M')) (C' : ShiftCoordinates K J)
  {B : CommGroupScheme (Spec (CommRingCat.of K))}
  (hB : IsSplitTorus B.toGrp) (r' : D'.X ≃+ characterLattice B)

omit [Fintype I] in
/-- The diagram on the ambient lattices induces the matrix on the embedded centers. -/
theorem centerMap_restriction (L : characterLattice B →+ characterLattice A)
    (hl : ∀ x, L (r' x) = r (T.pull x)) (χ : characterLattice B) :
    C.coord (characterLattice.comapHom (centerMap e b C hA r) (L χ)) =
      pullChar (matrix T e e' hk b c)
        (C'.coord (characterLattice.comapHom (centerMap e' c C' hB r') χ)) := by
  obtain ⟨x, rfl⟩ := r'.surjective χ
  rw [hl, centerMap_pull, centerMap_pull, matrix, rows_apply, pull_image]

end Diagram
end Langlands.Endoscopy.Weighted.InvariantCut
