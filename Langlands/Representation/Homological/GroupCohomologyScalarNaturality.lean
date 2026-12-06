import Langlands.Representation.Homological.GroupCohomologyScalarComparison

/-! # Naturality of the scalar comparison under group restriction -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Cohomology

open CategoryTheory groupCohomology
open scoped TensorProduct

variable {K L G H : Type} [Field K] [Field L] [Algebra K L] [Group G] [Group H]

local notation "R" => repRestrictScalars K L
local notation "M" => ModuleCat.restrictScalars (algebraMap K L)
local notation "c" => ComplexShape.up ℕ

/-- Restriction of scalars on cohomology commutes with the map induced by a group
homomorphism and an intertwiner from the restricted representation. -/
theorem groupCohomologyRestrictScalarsIso_map (i : H →* G)
    {B : Rep L G} {B' : Rep L H} (b : Rep.res i B ⟶ B') (q : ℕ) :
    (groupCohomologyRestrictScalarsIso K L q).hom.app B ≫
        (M).map (groupCohomology.map i b q) =
      groupCohomology.map (A := (R G).obj B) i ((R H).map b) q ≫
        (groupCohomologyRestrictScalarsIso K L q).hom.app B' := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat K) c q
  let u := cochainsMap i b
  let v := cochainsMap (A := (R G).obj B) i ((R H).map b)
  have h := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat L) c q).map u) M
  change F.map (((M).mapHomologicalComplex c).map u) ≫
      (((inhomogeneousCochains B').sc q).mapHomologyIso M).hom =
    (((inhomogeneousCochains B).sc q).mapHomologyIso M).hom ≫
      (M).map (groupCohomology.map i b q) at h
  simp only [groupCohomologyRestrictScalarsIso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.assoc]
  let eType (T : Type) [Group T] (A : Rep L T) :=
    inhomogeneousCochains ((R T).obj A) ⟶
      ((M).mapHomologicalComplex c).obj (inhomogeneousCochains A)
  change F.map (_ : eType G B) ≫ ((((inhomogeneousCochains B).sc q).mapHomologyIso M).hom ≫
      (M).map (groupCohomology.map i b q)) =
    F.map v ≫ F.map (_ : eType H B') ≫ (((inhomogeneousCochains B').sc q).mapHomologyIso M).hom
  rw [← h, ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp]
  congr 2

/-- The scalar comparison commutes with a compatible pair of restriction and
coefficient maps on the two fields. -/
theorem groupCohomologyScalarComparison_map (i : H →* G)
    {A : Rep K G} {A' : Rep K H} {B : Rep L G} {B' : Rep L H}
    (f : A ⟶ (R G).obj B) (f' : A' ⟶ (R H).obj B')
    (a : Rep.res i A ⟶ A') (b : Rep.res i B ⟶ B')
    (h : (Rep.resFunctor i).map f ≫ (R H).map b = a ≫ f') (q : ℕ) :
    (groupCohomology.map i b q).hom ∘ₗ groupCohomologyScalarComparison f q =
      groupCohomologyScalarComparison f' q ∘ₗ
        ((groupCohomology.map i a q).hom.baseChange L) := by
  apply LinearMap.ext
  intro z
  refine TensorProduct.inductionOn z ?_
    (fun _ _ hx hy => by simp only [map_add, hx, hy])
  intro l x
  change (groupCohomology.map i b q).hom (groupCohomologyScalarComparison f q (l ⊗ₜ[K] x)) =
    groupCohomologyScalarComparison f' q ((groupCohomology.map i a q).hom.baseChange L (l ⊗ₜ[K] x))
  rw [LinearMap.baseChange_tmul, groupCohomologyScalarComparison_tmul,
    groupCohomologyScalarComparison_tmul, map_smul]
  let E := groupCohomologyRestrictScalarsIso K L (G := G) q
  let E' := groupCohomologyRestrictScalarsIso K L (G := H) q
  have hNat : (groupCohomology.functor K G q).map f ≫ E.hom.app B ≫
        (M).map (groupCohomology.map i b q) =
      groupCohomology.map i a q ≫ (groupCohomology.functor K H q).map f' ≫ E'.hom.app B' := by
    rw [groupCohomologyRestrictScalarsIso_map, ← Category.assoc, ← Category.assoc]
    congr 1
    simp only [groupCohomology.functor_map, ← groupCohomology.map_comp, h]
    rfl
  exact congrArg (fun m : groupCohomology A q ⟶ (M).obj (groupCohomology B' q) =>
    l • (show groupCohomology B' q from m x)) hNat

end Langlands.Cohomology
