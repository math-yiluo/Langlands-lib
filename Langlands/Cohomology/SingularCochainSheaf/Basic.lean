import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Cohomology.ExactColimitQuasiIso
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Category.TopCat.Opens

/-!
# Singular cochains and their sheafification on a topological space

For a commutative ring `R` and an `R`-module `M`, this file defines

* the cochain complex `complex R M Y` of `M`-valued singular cochains of a topological space `Y`:
  in degree `n` it is the module of all functions from the singular `n`-simplices of `Y` to `M`,
  and its differential is the alternating sum of the coface maps;
* its augmentation `spaceAugmentation R M Y` by the constant functions on points;
* for a topological space `X`, the cochain complex of presheaves `presheafComplex R M X`, whose
  value on an open set `U` is `complex R M U`, and the cochain complex of sheaves
  `sheafComplex R M X` obtained by sheafifying it degreewise;
* the augmentation `augmentation R M X` of `sheafComplex R M X` by the constant sheaf of `M`;
* the comparison `globalComparison R M X` from the singular cochains of `X` (viewed as the open
  subspace `⊤`) to the global sections of `sheafComplex R M X`.

These are the objects of the classical comparison between singular and sheaf cohomology as
outlined in Petersen, *A remark on singular cohomology and sheaf cohomology*, §1.4.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Simplicial

universe u

namespace Langlands.Cohomology.SingularCochainSheaf

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- `M`-valued functions on a type, as a contravariant functor to `R`-modules. -/
@[simps]
def functions : (Type u)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj T := ModuleCat.of R (T.unop → M)
  map f := ModuleCat.ofHom (LinearMap.funLeft R M f.unop)

/-- The cosimplicial `R`-module of `M`-valued singular cochains of a topological space:
in degree `n`, all functions from the singular `n`-simplices to `M`. It is contravariant in
the space. -/
@[simps]
def cosimplicial : TopCat.{u}ᵒᵖ ⥤ CosimplicialObject (ModuleCat.{u} R) where
  obj Y := (TopCat.toSSet.obj Y.unop).rightOp ⋙ functions R M
  map f := Functor.whiskerRight (NatTrans.rightOp (TopCat.toSSet.map f.unop)) (functions R M)

/-- The singular cochain complex with coefficients in `M`, as a contravariant functor on
topological spaces: the alternating coface complex of `cosimplicial R M`. -/
def complexFunctor : TopCat.{u}ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  cosimplicial R M ⋙ AlgebraicTopology.alternatingCofaceMapComplex _

/-- The cochain complex of `M`-valued singular cochains of a topological space `Y`. -/
abbrev complex (Y : TopCat.{u}) : CochainComplex (ModuleCat.{u} R) ℕ :=
  (complexFunctor R M).obj (op Y)

/-- The constant functions on singular `n`-simplices. -/
def constantsIn (Y : TopCat.{u}) (n : ℕ) : M ⟶ ((cosimplicial R M).obj (op Y)).obj ⦋n⦌ :=
  ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id)

lemma constantsIn_comp_δ (Y : TopCat.{u}) (n : ℕ) (i : Fin (n + 2)) :
    constantsIn R M Y n ≫ ((cosimplicial R M).obj (op Y)).δ i = constantsIn R M Y (n + 1) := by
  ext
  rfl

/-- The constant functions on singular `0`-simplices, i.e. on points. -/
def constants (Y : TopCat.{u}) : M ⟶ (complex R M Y).X 0 :=
  constantsIn R M Y 0

lemma constantsIn_objD (Y : TopCat.{u}) :
    constantsIn R M Y 0 ≫
      AlgebraicTopology.AlternatingCofaceMapComplex.objD ((cosimplicial R M).obj (op Y)) 0 = 0 := by
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul, constantsIn_comp_δ]
  rw [← Finset.sum_smul, Fin.sum_univ_two]
  simp

lemma constants_d (Y : TopCat.{u}) : constants R M Y ≫ (complex R M Y).d 0 1 = 0 := by
  have h : (complex R M Y).d 0 1 =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD ((cosimplicial R M).obj (op Y)) 0 :=
    CochainComplex.of_d (fun n => ((cosimplicial R M).obj (op Y)).obj ⦋n⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD _) 0
  exact (congrArg (constants R M Y ≫ ·) h).trans (constantsIn_objD R M Y)

/-- The augmentation of the singular cochain complex of `Y` by the constant functions. -/
def spaceAugmentation (Y : TopCat.{u}) :
    (CochainComplex.single₀ (ModuleCat.{u} R)).obj M ⟶ complex R M Y :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨constants R M Y, constants_d R M Y⟩

variable (X : TopCat.{u})

/-- The cochain complex of presheaves of `M`-valued singular cochains on the open subsets of `X`:
its value on an open set `U` is `complex R M U`, and its restriction maps are given by
restricting singular simplices. -/
def presheafComplex : CochainComplex (X.Presheaf (ModuleCat.{u} R)) ℕ :=
  ExactColimit.functorComplex ((Opens.toTopCat X).op ⋙ complexFunctor R M)

/-- The degreewise sheafification of `presheafComplex R M X`. -/
def sheafComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex
    _).obj (presheafComplex R M X)

/-- The constant functions, as a map from the constant presheaf of `M` to the presheaf of
singular `0`-cochains. -/
def presheafConstants :
    (Functor.const (Opens X)ᵒᵖ).obj M ⟶ (presheafComplex R M X).X 0 where
  app U := constants R M ((Opens.toTopCat X).obj U.unop)
  naturality _ _ _ := rfl

lemma presheafConstants_d : presheafConstants R M X ≫ (presheafComplex R M X).d 0 1 = 0 := by
  ext U : 2
  exact constants_d R M ((Opens.toTopCat X).obj U.unop)

/-- The augmentation of `sheafComplex R M X` by the constant sheaf of `M`: the sheafification of
the constant functions. -/
def augmentation :
    (CochainComplex.single₀ (TopCat.Sheaf (ModuleCat.{u} R) X)).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj M) ⟶
      sheafComplex R M X :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨(presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map
        (presheafConstants R M X), by
      refine ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map_comp
        (presheafConstants R M X) ((presheafComplex R M X).d 0 1)).symm.trans ?_
      rw [presheafConstants_d, Functor.map_zero]
      rfl⟩

/-- The map from the singular cochains of `X` (the open subspace `⊤`) to the global sections of
`sheafComplex R M X`, given in each degree by the canonical map of a presheaf to its
sheafification, evaluated at `⊤`. -/
def globalComparison :
    complex R M ((Opens.toTopCat X).obj ⊤) ⟶
      ((Sheaf.CompactSupport.globalSections (X := X) (R := R)).mapHomologicalComplex _).obj
        (sheafComplex R M X) where
  f n := (toSheafify (Opens.grothendieckTopology X) ((presheafComplex R M X).X n)).app (op ⊤)
  comm' i j _ := by
    have h := NatTrans.congr_app
      (toSheafify_naturality (Opens.grothendieckTopology X) ((presheafComplex R M X).d i j))
      (op ⊤)
    simp only [NatTrans.comp_app] at h
    exact h.symm

end Langlands.Cohomology.SingularCochainSheaf
