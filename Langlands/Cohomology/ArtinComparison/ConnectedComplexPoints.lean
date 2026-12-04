import Langlands.AlgebraicGeometry.HenselianBirationalSolution.BirationalZMT
import Langlands.AlgebraicGeometry.PointTopology.ConnectedComplexAffinePoints
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyFamily
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks
import Langlands.AlgebraicGeometry.EtaleNormalLocallyIrreducible
import Langlands.Cohomology.ArtinComparison.ComplexEtaleSite
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Connectedness of the classical complex point space -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom]

private theorem connectedSpace_complexPoints_affine [IsAffine X.left] [IsIntegral X.left] :
    ConnectedSpace (complexPoints X) := by
  have : IsDomain (AffineCoordinateRing ℂ X) := inferInstanceAs (IsDomain Γ(X.left, ⊤))
  have : Algebra.FiniteType ℂ (AffineCoordinateRing ℂ X) := inferInstance
  change @ConnectedSpace (RingPoint ℂ X ℂ) (schemePointTopology ℂ X ℂ)
  rw [schemePointTopology_eq_affine]
  exact (affineSchemePointHomeomorph ℂ X ℂ).connectedSpace_iff.mpr
    (AlgPoint.connectedSpace_of_complexDomain (AffineCoordinateRing ℂ X))

private theorem exists_complexPoint_in_open (U : X.left.Opens) (hU : (U : Set X.left).Nonempty) :
    ∃ x : complexPoints X, x.left (IsLocalRing.closedPoint ℂ) ∈ U := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z, hz, hzclosed⟩ := nonempty_inter_closedPoints hU U.isOpen.isLocallyClosed
  let t : RationalPoint ℂ X :=
    Over.homMk (pointOfClosedPoint X.hom z hzclosed) (pointOfClosedPoint_comp X.hom z hzclosed)
  refine ⟨rationalPointEquiv ℂ X t, ?_⟩
  have h : (rationalPointEquiv ℂ X t).left (IsLocalRing.closedPoint ℂ) = z := by
    rw [rationalPointEquiv_left]
    exact pointOfClosedPoint_apply X.hom z hzclosed _
  rw [h]
  exact hz

omit [LocallyOfFiniteType X.hom] in
private theorem mem_range_openPointMap_of_mem (U : X.left.Opens)
    {x : complexPoints X} (hx : x.left (IsLocalRing.closedPoint ℂ) ∈ U) :
    x ∈ range ((schemePointTopCatFunctor ℂ ℂ).map (openOverι ℂ X U)) := by
  have hU : range x.left ⊆ range U.ι := by
    rintro _ ⟨z, rfl⟩
    have : Subsingleton (ringTest ℂ ℂ).left :=
      inferInstanceAs (Subsingleton (Spec (CommRingCat.of ℂ)))
    rw [show z = (IsLocalRing.closedPoint ℂ) from Subsingleton.elim _ _]
    exact ⟨⟨_, hx⟩, rfl⟩
  let w := IsOpenImmersion.lift U.ι x.left hU
  have hw : w ≫ U.ι = x.left := IsOpenImmersion.lift_fac U.ι x.left hU
  let t : complexPoints (openOver ℂ X U) := Over.homMk w (by
    change w ≫ (U.ι ≫ X.hom) = (ringTest ℂ ℂ).hom
    rw [← Category.assoc, hw, Over.w x])
  exact ⟨t, Over.OverMorphism.ext hw⟩

private theorem isConnected_range_openPointMap [IsIntegral X.left]
    (U : X.left.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsConnected (range ((schemePointTopCatFunctor ℂ ℂ).map (openOverι ℂ X U))) := by
  let V := openOver ℂ X U
  have : IsAffine V.left := hU
  have : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
  have : Nonempty V.left := inferInstanceAs (Nonempty U)
  have : IsIntegral V.left := isIntegral_of_isOpenImmersion U.ι
  have : ConnectedSpace (complexPoints V) := connectedSpace_complexPoints_affine V
  exact isConnected_range ((schemePointTopCatFunctor ℂ ℂ).map (openOverι ℂ X U)).hom.continuous

/-- The complex points of a locally finite type integral complex scheme are connected.
The topology is the actual scheme point topology. -/
theorem connectedSpace_complexPoints_of_isIntegral [IsIntegral X.left] :
    ConnectedSpace (complexPoints X) := by
  rw [connectedSpace_iff_univ]
  obtain ⟨z, _⟩ := exists_complexPoint_in_open X ⊤ (Set.univ_nonempty (α := X.left))
  refine ⟨⟨z, mem_univ z⟩, ?_⟩
  apply isPreconnected_of_forall_pair
  intro x _ y _
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (Opens.mem_top (x.left (IsLocalRing.closedPoint ℂ)) : x.left (IsLocalRing.closedPoint ℂ) ∈ (⊤ : X.left.Opens))
  obtain ⟨V, hV, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (Opens.mem_top (y.left (IsLocalRing.closedPoint ℂ)) : y.left (IsLocalRing.closedPoint ℂ) ∈ (⊤ : X.left.Opens))
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have : Nonempty V := ⟨⟨_, hy⟩⟩
  let S := range ((schemePointTopCatFunctor ℂ ℂ).map (openOverι ℂ X U))
  let T := range ((schemePointTopCatFunctor ℂ ℂ).map (openOverι ℂ X V))
  have hUV : ((U ⊓ V : X.left.Opens) : Set X.left).Nonempty := by
    have h := (IrreducibleSpace.isIrreducible_univ X.left).2
      (U : Set X.left) (V : Set X.left) U.isOpen V.isOpen
      ⟨_, mem_univ _, hx⟩ ⟨_, mem_univ _, hy⟩
    simpa only [univ_inter, TopologicalSpace.Opens.coe_inf] using h
  obtain ⟨w, hw⟩ := exists_complexPoint_in_open X (U ⊓ V) hUV
  have hST : (S ∩ T).Nonempty :=
    ⟨w, mem_range_openPointMap_of_mem X U hw.1, mem_range_openPointMap_of_mem X V hw.2⟩
  refine ⟨S ∪ T, subset_univ _, Or.inl (mem_range_openPointMap_of_mem X U hx),
    Or.inr (mem_range_openPointMap_of_mem X V hy), ?_⟩
  exact ((isConnected_range_openPointMap X U hU).union hST
    (isConnected_range_openPointMap X V hV)).isPreconnected

/-- A connected smooth complex scheme has connected complex points. -/
theorem connectedSpace_complexPoints_of_smooth [Smooth X.hom] [ConnectedSpace X.left] :
    ConnectedSpace (complexPoints X) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hdom (x : X.left) : IsDomain (X.left.presheaf.stalk x) :=
    (Langlands.AlgebraicGeometry.smoothNormalDomainStalks (.of ℂ) X.hom inferInstance x).1
  have hirr : Langlands.AlgebraicGeometry.EtaleNormalLocallyIrreducible.IsLocallyPreirreducible X.left :=
    fun x => by
      obtain ⟨U, hx, hU⟩ :=
        Langlands.AlgebraicGeometry.HenselianBirationalSolution.exists_isIrreducible_open_nhds hdom x
      exact ⟨U, U.isOpen, hx, hU.2⟩
  have : IrreducibleSpace X.left :=
    Langlands.AlgebraicGeometry.EtaleNormalLocallyIrreducible.irreducibleSpace_of_connectedSpace hirr
  have : IsReduced X.left := Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_of_isReduced X.hom
  have : IsIntegral X.left := isIntegral_of_irreducibleSpace_of_isReduced X.left
  exact connectedSpace_complexPoints_of_isIntegral X

end Langlands.Cohomology.ArtinComparison
