import Langlands.AlgebraicGeometry.OpenImmersionRationalPoints
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelOpenContainment
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelOrderedCell
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.KernelOrderedProductChart
import Langlands.GroupScheme.KernelProductChartGeometry

/-! # Connected special fibres through an ordered open cell

Let `M` be a smooth integral model over a Henselian local domain with algebraically closed
residue field, and let the ordered multiplication of finitely many factor models `N i → M`,
smooth with geometrically connected fibres, be an open immersion. If every integral point of
`M` is an ordered product of integral points of the factors, the special fibre of `M` is
connected: the special fibre of the cell is connected and open, and every rational point of the
special fibre of `M` lies in it.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open RelativeRoot

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))}

section Local

variable [IsLocalRing R]

/-- **Reductions through an open subscheme.** If the closed point of an integral section of
`M` lies in the range of an open immersion `j : P → M`, its reduction factors through the
special fibre of `j`. -/
theorem exists_reduction_lift_of_closedPoint_mem (M : IntegralModel R K G)
    {P : Over (Spec (CommRingCat.of R))} (j : P ⟶ M.group.X) [IsOpenImmersion j.left]
    (x : M.integralSections)
    (hx : x.left (IsLocalRing.closedPoint R) ∈ Set.range j.left) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of (IsLocalRing.ResidueField R)))) ⟶
        (Over.pullback (residueBaseMap R)).obj P,
      y ≫ (Over.pullback (residueBaseMap R)).map j = M.reduction x := by
  obtain ⟨y0, hy0⟩ := exists_section_lift_of_closedPoint_mem j x hx
  have hy : y0.left ≫ j.left = x.left := by
    rw [← hy0]
    rfl
  have hw : (residueBaseMap R ≫ y0.left) ≫ P.hom = 𝟙 _ ≫ residueBaseMap R := by
    rw [← Over.w j, Category.assoc, ← Category.assoc y0.left, hy, Over.w x]
    simp
  have heq : pullback.lift (residueBaseMap R ≫ y0.left) (𝟙 _) hw ≫
      ((Over.pullback (residueBaseMap R)).map j).left = (M.reduction x).left := by
    rw [M.reduction_left]
    change pullback.lift _ _ _ ≫
      pullback.lift (pullback.fst _ _ ≫ j.left) (pullback.snd _ _) _ = _
    apply pullback.hom_ext
    · simp [hy]
    · simp
  exact ⟨Over.homMk (pullback.lift (residueBaseMap R ≫ y0.left) (𝟙 _) hw)
    (pullback.lift_snd _ _ _), Over.OverMorphism.ext heq⟩

end Local

section Cell

variable {n : ℕ} {A : Fin n → GroupScheme (Spec (CommRingCat.of K))} {incl : ∀ i, A i ⟶ G}
  {N : ∀ i, IntegralModel R K (A i)}

/-- The finite product of models with smooth, geometrically connected structure morphisms
has a geometrically connected structure morphism. -/
theorem geometricallyConnected_finiteProduct
    (hN : ∀ i, Smooth (N i).group.X.hom ∧ (N i).HasGeometricallyConnectedFibres) :
    GeometricallyConnected (∏ᶜ fun i => (N i).group).X.hom := by
  have h := smooth_geometricallyConnected_pi
    (fun r : ULift.{u} (Fin n) => (N r.down).group) (fun r => hN r.down)
  let e := finiteProductUniverseIso (fun i => (N i).group)
  rw [← Over.w e.inv]
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected e.inv.left _).mpr
    h.2

variable [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)]

/-- **Connected special fibre through an ordered open cell.** Let `R` be a Henselian local
domain with algebraically closed residue field, `M` a smooth model, and `φ i : N i → M` model
homomorphisms from models smooth with geometrically connected fibres, whose ordered
multiplication is an open immersion. If every integral point of `M` has generic point an
ordered product of generic points of integral points of the `N i`, the special fibre of `M` is
connected. -/
theorem connectedSpace_specialFibre_of_orderedCell (M : IntegralModel R K G) (hM : M.IsSmooth)
    (φ : ∀ i, (N i).Hom M (incl i))
    (hcell : IsOpenImmersion (orderedMultiplication fun i => (φ i).hom).left)
    (hN : ∀ i, Smooth (N i).group.X.hom ∧ (N i).HasGeometricallyConnectedFibres)
    (hfac : ∀ g : M.integralSections, ∃ z : ∀ i, (N i).integralSections,
      M.integralPointMap g = (List.ofFn fun i =>
        rationalPoints.map (incl i) ((N i).integralPointMap (z i))).prod) :
    ConnectedSpace M.specialFibre.X.left := by
  let c := orderedMultiplication fun i => (φ i).hom
  have : GeometricallyConnected (∏ᶜ fun i => (N i).group).X.hom :=
    geometricallyConnected_finiteProduct hN
  have : ConnectedSpace ((Over.pullback (residueBaseMap R)).obj
      (∏ᶜ fun i => (N i).group).X).left :=
    GeometricallyConnected.geometrically_connectedSpace
      (f := (∏ᶜ fun i => (N i).group).X.hom) (residueBaseMap R) (pullback.fst _ _)
      (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
  have : IsOpenImmersion ((Over.pullback (residueBaseMap R)).map c).left :=
    specialFibre_pullback_map_isOpenImmersion M c
  have : LocallyOfFiniteType M.specialFibre.X.hom := by
    have : Smooth M.group.X.hom := hM
    change LocallyOfFiniteType (pullback.snd M.group.X.hom (residueBaseMap R))
    infer_instance
  refine Langlands.AlgebraicGeometry.ClosedRationalPoints.connectedSpace_of_isOpenImmersion_of_forall_rationalPoint
    ((Over.pullback (residueBaseMap R)).map c) ?_
  intro y
  obtain ⟨g, hgy⟩ := M.reduction_surjective hM y
  obtain ⟨z, hz⟩ := hfac g
  have hg : (finiteProductPointsEquiv (fun i => (N i).group) _).symm z ≫ c = g := by
    apply M.integralPointMap_injective
    rw [hz, finiteProductPointsEquiv_symm_orderedMultiplication,
      integralPointMap_orderedPoints φ z]
  obtain ⟨w, hw⟩ := exists_reduction_lift_of_closedPoint_mem M c g
    ⟨_, by rw [← hg]; rfl⟩
  exact ⟨w, hw.trans hgy⟩

end Cell

end Langlands.GroupScheme.IntegralModel
