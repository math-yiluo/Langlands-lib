import Langlands.Geometry.Building.RootLieParametrization
import Langlands.Geometry.Building.KPSplitCentralizerLie
import Langlands.Geometry.Building.LatticeTree
import Langlands.GroupScheme.Lie.SelfCentralizing

/-! # Root bounds for the Lie filtration in split coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData Langlands.LocalField
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Geometry.Building.ParahoricBuildingData

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of F) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of F) 1

local notation "R" => 𝒪[F]
local notation "V" => VectorGroup.groupScheme (CommRingCat.of F) 1
local notation "ν" => algebraicExtensionAddValuation F F

/-- A root coordinate at a point of the apartment with a specified additive
constant in its value formula. The whole root group is parametrized. -/
def IsRootCoordinateAt (x : P.Apartment) (α : relativeRoots P.i) (u : V ⟶ G) (b : ℝ) : Prop :=
  VectorGroup.IsTorusEquivariant P.i u α.1 ∧
    (RelativeRoot.subgroup P.i α.1).IsRepresentedBy u ∧
    ∀ w : F, x.val α.1 (rationalPoints.map u (gaRationalEquiv F (Multiplicative.ofAdd w))) =
      ν w + (b : WithTop ℝ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem adjoint_rootLieParametrization (g : rationalPoints G) (u : V ⟶ G) (z : F) :
    GenericLie.adjoint R g (rootLieParametrization u z) =
      rootLieParametrization (u ≫ (G.innerIso g).hom) z := by
  rw [GenericLie.adjoint_apply, rootLieParametrization_apply, LinearEquiv.apply_symm_apply,
    map_smul, rootLieParametrization_apply, Lie.targetMapLinear_comp, LinearMap.comp_apply,
    Lie.targetMapLinear_innerIso, constantPoint_eq_sectionsCoeffEquiv]

theorem rootLieParametrization_mem_weightSpace {α : characterLattice P.S} {u : V ⟶ G}
    (hu : VectorGroup.IsTorusEquivariant P.i u α) (z : F) :
    GenericLie.equiv R G (rootLieParametrization u z) ∈ weightSpace P.i α := by
  rw [rootLieParametrization_apply, LinearEquiv.apply_symm_apply]
  exact Submodule.smul_mem _ _ (hu.lie_range_le_weightSpace ⟨_, rfl⟩)

open LieFiltrationData

/-- The group value determines the individual shifted Lie lattice test, even at negative
depth. The additive coordinate may include a factor of valuation zero. -/
theorem mem_rootLie_adjoint_iff (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u}) (hOrder : MinimalCongruentOrderStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∉ relativeRoots P.i)
    (g : rationalPoints G) (u : V ⟶ G)
    (hu : VectorGroup.IsTorusEquivariant P.i (u ≫ (G.innerIso g).hom) α.1)
    (hr : (RelativeRoot.subgroup P.i α.1).IsRepresentedBy (u ≫ (G.innerIso g).hom))
    (b : ℝ) (hv : ∀ w : F, x.val α.1 (rationalPoints.map (u ≫ (G.innerIso g).hom)
      (gaRationalEquiv F (Multiplicative.ofAdd w))) = ν w + (b : WithTop ℝ))
    {π : R} (hπ : ν (π : F) = 1) {c : F} (hc : ν c = 0) (r : ℝ) (z : F) :
    (π ^ indexShift r) • GenericLie.adjoint R g (rootLieParametrization u (z * c)) ∈
        (P.lieFiltrationData hZ hU hOrder hP).rootLie x α (shiftedIndex r) ↔
      ((r - b : ℝ) : WithTop ℝ) ≤ ν z := by
  rw [adjoint_rootLieParametrization, GenericLie.smul_def, ← map_smul, smul_eq_mul,
    P.rootLieParametrization_mem_iff hZ hU hOrder hP x α h2a hu hr, KPApartmentData.mem_filtration]
  refine (and_iff_right (hr.pointsEquiv _ _).property).trans ?_
  rw [hv]
  change ((r + indexShift r : ℝ) : WithTop ℝ) ≤ ν (algebraMap R F (π ^ indexShift r) * (z * c)) +
    (b : WithTop ℝ) ↔ _
  change ν (algebraMap R F π) = 1 at hπ
  rw [map_pow, AddValuation.map_mul, AddValuation.map_mul, hc, add_zero,
    AddValuation.map_pow, hπ, ← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_one,
    WithTop.coe_add, add_comm (r : WithTop ℝ), add_assoc,
    WithTop.add_le_add_iff_left WithTop.coe_ne_top]
  have he : ((r - b : ℝ) : WithTop ℝ) + (b : WithTop ℝ) = (r : WithTop ℝ) := by
    rw [← WithTop.coe_add, sub_add_cancel]
  rw [← he, WithTop.add_le_add_iff_right WithTop.coe_ne_top]

/-- Test a toral tangent and a finite sum of distinct root derivatives in one
translated apartment. The real depth is arbitrary and the root coordinates
can be scaled independently by units of order zero. -/
theorem mem_lieFiltrationReal_adjoint_iff_split
    (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
    (hOrder : MinimalCongruentOrderStatement.{u}) (hP : P.SatisfiesApartmentAxioms)
    (hred : ∀ α : relativeRoots P.i, 2 • α.1 ∉ relativeRoots P.i)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (g : rationalPoints G)
    (e : T.toGrp ≅ P.S.toGrp) (he : e.hom ≫ P.i = i ≫ (G.innerIso g).hom)
    (x : P.Apartment) {J : Type v} [Fintype J] {a : J → relativeRoots P.i}
    (ha : Function.Injective a) (u : J → (V ⟶ G)) (b : J → ℝ)
    (hu : ∀ j, P.IsRootCoordinateAt x (a j) (u j ≫ (G.innerIso g).hom) (b j))
    (c : J → Fˣ) (hc : ∀ j, localFieldOrder F (c j) = 0)
    (r : ℝ) (X : GenericLie R T.toGrp) (z : J → F) :
    GenericLie.adjoint R g (GenericLie.map R i X +
        ∑ j, rootLieParametrization (u j) (z j * (c j : F))) ∈
        (P.lieFiltrationData hZ hU hOrder hP).lieFiltrationReal x r ↔
      (∀ χ, (r : WithTop ℝ) ≤ ν (toralLieCoordinates R T X χ)) ∧
        ∀ j, ((r - b j : ℝ) : WithTop ℝ) ≤ ν (z j) := by
  let π := LatticeTree.uniformizerInt F
  have hπ : ν (π : F) = 1 := by
    have h := algebraicExtensionAddValuation_base_of_ord_eq F F (n := 1)
      (x := LocalField.uniformizer F) (by simp)
    rw [Int.cast_one, WithTop.coe_one] at h
    exact h
  have h0 : GenericLie.equiv R G (GenericLie.adjoint R g (GenericLie.map R i X)) ∈
      weightSpace P.i 0 := by
    have hm : GenericLie.adjoint R g (GenericLie.map R i X) =
        GenericLie.map R (i ≫ (G.innerIso g).hom) X := by
      rw [GenericLie.map_comp, GenericLie.adjoint_apply, GenericLie.map_apply R (G.innerIso g).hom,
        Lie.targetMapLinear_innerIso, constantPoint_eq_sectionsCoeffEquiv]
    let : IsAffineHom P.S.toGrp.X.hom := P.isMaximalSplitTorus.isSplitSubtorus.1.isAffineHom
    rw [hm, ← he, GenericLie.map_comp, GenericLie.map_apply R P.i, LinearEquiv.apply_symm_apply]
    exact (Lie.zeroWeightMap P.i (GenericLie.equiv R P.S.toGrp (GenericLie.map R e.hom X))).property
  have hw (j : J) : GenericLie.equiv R G (GenericLie.adjoint R g
      (rootLieParametrization (u j) (z j * (c j : F)))) ∈ weightSpace P.i (a j).1 := by
    rw [adjoint_rootLieParametrization]
    exact P.rootLieParametrization_mem_weightSpace (hu j).1 _
  rw [map_add, map_sum, LieFiltrationData.mem_lieFiltrationReal_iff_components _ hred ha h0 hw
    (LatticeTree.uniformizerInt_irreducible F), P.mem_centralizerLieImage_adjoint_iff
      hZ hU hOrder hP i hi g e he hπ]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  have hc' : ν (c j : F) = 0 := by
    have h : ν (c j : F) = (localFieldOrder F (c j) : WithTop ℝ) :=
      algebraicExtensionAddValuation_base_unit F F (c j)
    rw [h, hc, WithTop.coe_zero]
  exact P.mem_rootLie_adjoint_iff hZ hU hOrder hP x (a j) (hred _) g (u j)
    (hu j).1 (hu j).2.1 (b j) (hu j).2.2 hπ hc' r (z j)

end Langlands.Geometry.Building.ParahoricBuildingData
