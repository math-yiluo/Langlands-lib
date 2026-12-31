import Langlands.Geometry.Building.KPSplitRootLie
import Langlands.Endoscopy.Weighted.FacetChevalleyLieCoordinates

/-! # Lie lattice inequalities from the values of pinned root coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.Geometry.Building Langlands.LocalField
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] rootsFinite

variable {D : BasedDatum.{i,x,y}} {R : Set D.I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (Bd : KPBuildingDatum G) (hP : Bd.base.SatisfiesApartmentAxioms)
  (c : ChevalleyLieCoordinates R G) (v : ToralPoint D ℚ)

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of F) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of F) 1

/-- The split coordinate inequalities at the point where the conjugated
pinned parametrizations have their prescribed root values. -/
theorem ChevalleyLieCoordinates.bounds_iff_of_rootCoordinates
    (hred : ∀ α : relativeRoots Bd.base.i, 2 • α.1 ∉ relativeRoots Bd.base.i)
    (g : rationalPoints G) (e : c.p.torus.toGrp ≅ Bd.base.S.toGrp)
    (he : e.hom ≫ Bd.base.i = c.p.inclusion ≫ (G.innerIso g).hom)
    (x' : Bd.base.Apartment) {a : R → relativeRoots Bd.base.i} (ha : Function.Injective a)
    (hu : ∀ j, Bd.base.IsRootCoordinateAt x' (a j)
      ((c.p.chevalleyRootParametrization c.model (c.L.index.symm j)).hom ≫ (G.innerIso g).hom)
      (v (D.datum.root j) : ℝ))
    (s : ℚ) (X : ToralPoint D F) (z : R → F) :
    ((∀ χ, ((s : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation F F (X χ)) ∧
      ∀ a : R, ((rootDepth v s a : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation F F (z a)) ↔
      GenericLie.adjoint 𝒪[F] g (c.expand X z) ∈
        (kpLieFiltration Bd hP).lieFiltrationReal x' (s : ℝ) := by
  let : IsAffineHom c.p.torus.toGrp.X.hom := c.p.isSplitTorus.isAffineHom
  let u := fun j : R => (c.p.chevalleyRootParametrization c.model (c.L.index.symm j)).hom
  obtain ⟨ξ, hξ, ht⟩ := c.tangent X
  let Y := (GenericLie.equiv 𝒪[F] c.p.torus.toGrp).symm (Additive.ofMul ξ)
  have hcoord (χ : D.X) :
      toralLieCoordinates 𝒪[F] c.p.torus Y (c.L.weight χ) = X χ :=
    (hξ (c.L.weight χ)).symm.trans (c.L.coordinates_apply X χ)
  have hexp : (GenericLie.equiv 𝒪[F] G).symm (c.expand X z) =
      GenericLie.map 𝒪[F] c.p.inclusion Y +
        ∑ j, ParahoricBuildingData.rootLieParametrization (u j) (z j * (c.factor j : F)) := by
    rw [ChevalleyLieCoordinates.expand, ht, map_add, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [ChevalleyLieCoordinates.root, smul_smul]
    rfl
  change _ ↔ GenericLie.adjoint 𝒪[F] g ((GenericLie.equiv 𝒪[F] G).symm (c.expand X z)) ∈ _
  rw [hexp, Bd.base.mem_lieFiltrationReal_adjoint_iff_split
    Langlands.Geometry.Building.centralizerModel affineRootGroupModel minimalCongruentOrder hP
    hred c.p.inclusion c.p.isMaximalTorus g e he x' ha u (fun j => (v (D.datum.root j) : ℝ))
    hu c.factor c.order]
  refine and_congr ?_ (by simp only [rootDepth, Rat.cast_sub])
  rw [c.L.weight.surjective.forall]
  simp only [hcoord]

end Langlands.Endoscopy.Weighted.Facet
