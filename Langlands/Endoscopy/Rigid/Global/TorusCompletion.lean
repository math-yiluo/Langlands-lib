import Langlands.Endoscopy.Rigid.Global.TorusCoefficients
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange

/-! # Cocharacter lattices at a completion

Restriction to the chosen decomposition group and extension of geometric
cocharacters along the chosen embedding of closures. This gives the local
lattice in Kaletha, *Global rigid inner forms*, Theorem 3.7.3.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois CocharacterData
open GroupScheme.TorusPointsTensorGalois GroupScheme.StarActionFiniteStage
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  (v : Place F) {S T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)
local notation "b" => algebraBaseMap F (Completion v)
local notation "j" => algebraBaseMap (Completion v) M
local notation "c" => algebraBaseMap F M
local notation "hc" => Lie.algebraBaseMap_tower (k := F) («K» := Completion v) («L» := M)

/-- Base change of the torus homomorphism to the completion. -/
abbrev completionMap (q : S ⟶ T) := (CommGroupScheme.baseChange b).map q

/-- Extend cocharacters through the chosen embedding, then identify the direct
base change with the iterated base change through the completion. -/
def completionLattice (hS : IsTorus S.toGrp) :
    Ylat F K S ≃ₗ[ℤ] Ylat L M (baseChanged F L S) := by
  letI : Algebra K M := (embedding ιF v).toRingHom.toAlgebra
  letI : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' (embedding ιF v).comp_algebraMap.symm
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) S hS
  let e := AddEquiv.ofBijective (cocharacterLattice.towerExtension F K M S)
    (cocharacterLattice.towerExtension_bijective F K M S hs)
  exact (e.trans (cocharacterLattice.congr (towerIsoOf b j S c hc))).toIntLinearEquiv

theorem completionLattice_action (hS : IsTorus S.toGrp) (σ : Gal(M/L)) (y : Ylat F K S) :
    completionLattice ιF v hS (LocalDuality.torusAction F K S (decomp ιF v σ) y) =
      LocalDuality.torusAction L M (baseChanged F L S) σ (completionLattice ιF v hS y) := by
  let : Algebra K M := (embedding ιF v).toRingHom.toAlgebra
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' (embedding ιF v).comp_algebraMap.symm
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) S hS
  have ht := hs.baseChange_fieldTower F K M S.toGrp
  let d := cocharacterLattice.congr (towerIsoOf b j S c hc)
  exact (congrArg d (cocharacterLattice.towerExtension_galois F K M S hs
    (decomp ιF v σ) (σ.restrictScalars F)
    (fun x => (decompositionHom_apply (embedding ιF v) σ x).symm) y)).trans
      (cocharacterLattice.galoisRepresentation_scalarExtension F L M S ht σ
        (cocharacterLattice.towerExtension F K M S y))

omit [NumberField F] in
private theorem towerExtension_map {E P : Type u} [Field E] [Field P]
    [Algebra F E] [Algebra F P] [Algebra E P] [IsScalarTower F E P]
    (q : S ⟶ T) (x : Ylat F E S) :
    cocharacterLattice.towerExtension F E P T (x ≫ (CommGroupScheme.baseChange
      (algebraBaseMap F E)).map q) = cocharacterLattice.towerExtension F E P S x ≫
        (CommGroupScheme.baseChange (algebraBaseMap F P)).map q := by
  simp only [cocharacterLattice.towerExtension, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    cocharacterLattice.baseChange_comp, cocharacterLattice.congr_apply, Iso.symm_hom, Category.assoc]
  have h := towerIsoOf_hom_naturality (algebraBaseMap F E) (algebraBaseMap E P) T
    (algebraBaseMap F P) Lie.algebraBaseMap_tower q
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
  rw [← h]

theorem completionLattice_map (q : S ⟶ T) (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)
    (x : Ylat F K S) : completionLattice ιF v hT (latticeMap q x) =
      latticeMap (completionMap v q) (completionLattice ιF v hS x) := by
  let : Algebra K M := (embedding ιF v).toRingHom.toAlgebra
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' (embedding ιF v).comp_algebraMap.symm
  change cocharacterLattice.congr (towerIsoOf b j T c hc)
    (cocharacterLattice.towerExtension F K M T (x ≫ (CommGroupScheme.baseChange
      (algebraBaseMap F K)).map q)) =
    cocharacterLattice.congr (towerIsoOf b j S c hc)
      (cocharacterLattice.towerExtension F K M S x) ≫ (CommGroupScheme.baseChange j).map
        ((CommGroupScheme.baseChange b).map q)
  rw [towerExtension_map, cocharacterLattice.congr_apply, cocharacterLattice.congr_apply,
    Category.assoc, towerIsoOf_hom_naturality, Category.assoc]

variable (q : S ⟶ T) (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)

private theorem equiv_sub {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃ₗ[ℤ] B) (x y : A) : e (x - y) = e x - e y := map_sub e x y

include hS in
theorem completionLattice_augmentation :
    ((torusCoefficients K q).augmentationAt ((absoluteSystem ιF).dot v)).map
        (completionLattice ιF v hT).toLinearMap =
      augmentationImage («K» := M) (completionMap v q) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, y, hσ, hy, rfl⟩
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨τ, rfl⟩ := (absoluteSystem_stabilizer ιF v σ).mp hσ
    apply Submodule.subset_span
    refine ⟨τ, completionLattice ιF v hS x, ?_⟩
    change completionLattice ιF v hT
      (LocalDuality.torusAction F K T (decomp ιF v τ) (latticeMap q x) - latticeMap q x) = _
    rw [equiv_sub, completionLattice_action, completionLattice_map ιF v q hS hT]
  · apply Submodule.span_le.mpr
    rintro _ ⟨τ, y, rfl⟩
    obtain ⟨x, rfl⟩ := (completionLattice ιF v hS).surjective y
    refine ⟨LocalDuality.torusAction F K T (decomp ιF v τ) (latticeMap q x) - latticeMap q x,
      Submodule.subset_span ⟨decomp ιF v τ, latticeMap q x,
        (absoluteSystem_stabilizer ιF v _).mpr ⟨τ, rfl⟩, ⟨x, rfl⟩, rfl⟩, ?_⟩
    rw [LinearEquiv.coe_coe, equiv_sub, completionLattice_action, completionLattice_map ιF v q hS hT]

/-- The stabilizer quotient at the chosen place agrees with the local rigid
cocharacter group over the completion. -/
def completionPlusEquiv :
    (torusCoefficients K q).LocalTor ((absoluteSystem ιF).dot v) ≃ₗ[ℤ]
      YbarPlusTor («K» := M) (completionMap v q) :=
  torsionEquiv (Submodule.Quotient.equiv _ _ (completionLattice ιF v hT)
    (completionLattice_augmentation ιF v q hS hT))

/-- Localization written in the cocharacters of the base-changed tori. -/
def torusLocalization : TorusPlusTor ιF q →ₗ[ℤ] YbarPlusTor («K» := M) (completionMap v q) :=
  (completionPlusEquiv ιF v q hS hT).toLinearMap.comp
    (cocharacterLocalization ιF (torusCoefficients K q) v)

theorem torusLocalization_support (x : TorusPlusTor ιF q) :
    {w | torusLocalization ιF w q hS hT x ≠ 0}.Finite := by
  obtain ⟨s, hs⟩ := (absoluteSystem ιF).localizeTor_support (torusCoefficients K q) x
  refine s.finite_toSet.subset fun w hw => (hs w).resolve_right fun he => hw ?_
  exact (congrArg (completionPlusEquiv ιF w q hS hT) he).trans (LinearEquiv.map_zero _)

end Langlands.Endoscopy.Rigid.Global
