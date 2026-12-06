import Langlands.Cohomology.CompactScalarExtension
import Langlands.Cohomology.DivisibleSystem.ScalarExtension
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! # Scalar restriction and comparison for group cohomology -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Cohomology

open CategoryTheory groupCohomology
open scoped TensorProduct
open Langlands.Cohomology.CompactScalarExtension

variable (K L : Type) [Field K] [Field L] [Algebra K L] {G : Type} [Group G]

local notation "R" => repRestrictScalars K L G
local notation "M" => ModuleCat.restrictScalars (algebraMap K L)
local notation "c" => ComplexShape.up ℕ

private def cochainsRestrictScalarsObjIso (A : Rep L G) :
    inhomogeneousCochains ((R).obj A) ≅
      ((M).mapHomologicalComplex c).obj (inhomogeneousCochains A) :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    let X := (inhomogeneousCochains ((R).obj A)).X i
    let Y := (M).obj ((inhomogeneousCochains A).X i)
    { hom := ModuleCat.ofHom (X := X) (Y := Y)
        { toFun := fun f g => RestrictScalars.addEquiv K L A (f g)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      inv := ModuleCat.ofHom (X := Y) (Y := X)
        { toFun := fun f g => (RestrictScalars.addEquiv K L A).symm (f g)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      hom_inv_id := by ext f; rfl
      inv_hom_id := by ext f; rfl }) fun i j hij => by
    change i + 1 = j at hij
    subst j
    rw [Functor.mapHomologicalComplex_obj_d, groupCohomology.inhomogeneousCochains.d_def,
      groupCohomology.inhomogeneousCochains.d_def]
    ext f
    funext g
    let fL : (Fin i → G) → A := fun x => RestrictScalars.addEquiv K L A (f x)
    change A.ρ (g 0) (fL fun a => g a.succ) +
        ∑ a : Fin (i + 1), (-1 : L) ^ (a.val + 1) • fL (Fin.contractNth a (· * ·) g) =
      A.ρ (g 0) (fL fun a => g a.succ) +
        ∑ a : Fin (i + 1), algebraMap K L ((-1 : K) ^ (a.val + 1)) •
          fL (Fin.contractNth a (· * ·) g)
    simp only [map_pow, map_neg, map_one]

private def cochainsRestrictScalarsIso :
    (R) ⋙ cochainsFunctor K G ≅ cochainsFunctor L G ⋙ (M).mapHomologicalComplex c :=
  NatIso.ofComponents (cochainsRestrictScalarsObjIso K L) fun _ => by
    ext i f
    rfl

private def homologyRestrictScalarsIso (q : ℕ) :
    (M).mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor (ModuleCat K) c q ≅
      HomologicalComplex.homologyFunctor (ModuleCat L) c q ⋙ M :=
  NatIso.ofComponents (fun C => (C.sc q).mapHomologyIso M) fun f =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat L) c q).map f) M

/-- Restriction of scalars commutes naturally with every degree of group
cohomology, by restriction of the inhomogeneous cochains. -/
def groupCohomologyRestrictScalarsIso (q : ℕ) :
    (R) ⋙ groupCohomology.functor K G q ≅ groupCohomology.functor L G q ⋙ M :=
  Functor.isoWhiskerRight (cochainsRestrictScalarsIso K L)
      (HomologicalComplex.homologyFunctor (ModuleCat K) c q) ≪≫
    Functor.isoWhiskerLeft (cochainsFunctor L G) (homologyRestrictScalarsIso K L q)

variable {K L}
variable {A A' : Rep K G} {B B' : Rep L G}

/-- The scalar-linear cohomology comparison induced by a coefficient map from
`A` to the restriction of `B`. -/
def groupCohomologyScalarComparison (f : A ⟶ (R).obj B) (q : ℕ) :
    L ⊗[K] groupCohomology A q →ₗ[L] groupCohomology B q := by
  change L ⊗[K] groupCohomology A q →ₗ[L] (M).obj (groupCohomology B q)
  letI : IsScalarTower K L ((M).obj (groupCohomology B q)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact LinearMap.liftBaseChange L
    ((groupCohomology.functor K G q).map f ≫
      (groupCohomologyRestrictScalarsIso K L q).hom.app B).hom

theorem groupCohomologyScalarComparison_tmul (f : A ⟶ (R).obj B) (q : ℕ)
    (l : L) (x : groupCohomology A q) :
    groupCohomologyScalarComparison f q (l ⊗ₜ x) =
      l • (show groupCohomology B q from
        (groupCohomologyRestrictScalarsIso K L q).hom.app B
          ((groupCohomology.functor K G q).map f x)) := rfl

/-- A commutative square of coefficient maps induces a commutative square of
scalar comparison maps on group cohomology. -/
theorem groupCohomologyScalarComparison_natural (f : A ⟶ (R).obj B)
    (f' : A' ⟶ (R).obj B') (a : A ⟶ A') (b : B ⟶ B')
    (h : f ≫ (R).map b = a ≫ f') (q : ℕ) :
    ((groupCohomology.functor L G q).map b).hom ∘ₗ groupCohomologyScalarComparison f q =
      groupCohomologyScalarComparison f' q ∘ₗ
        (((groupCohomology.functor K G q).map a).hom.baseChange L) := by
  apply LinearMap.ext
  intro z
  refine TensorProduct.inductionOn z ?_
    (fun _ _ hx hy => by simp only [map_add, hx, hy])
  intro l x
  change ((groupCohomology.functor L G q).map b).hom
      (groupCohomologyScalarComparison f q (l ⊗ₜ[K] x)) =
    groupCohomologyScalarComparison f' q
      (((groupCohomology.functor K G q).map a).hom.baseChange L (l ⊗ₜ[K] x))
  rw [LinearMap.baseChange_tmul, groupCohomologyScalarComparison_tmul,
    groupCohomologyScalarComparison_tmul, map_smul]
  let E := groupCohomologyRestrictScalarsIso K L (G := G) q
  let H := groupCohomology.functor K G q
  have hNat : H.map f ≫ E.hom.app B ≫ (M).map ((groupCohomology.functor L G q).map b) =
      H.map a ≫ H.map f' ≫ E.hom.app B' := by
    have hb := E.hom.naturality b
    change H.map ((R).map b) ≫ E.hom.app B' =
      E.hom.app B ≫ (M).map ((groupCohomology.functor L G q).map b) at hb
    rw [← hb, ← Category.assoc, ← H.map_comp, h, H.map_comp, Category.assoc]
  exact congrArg (fun F : groupCohomology A q ⟶ (M).obj (groupCohomology B' q) =>
    l • (show groupCohomology B' q from F x)) hNat

end Langlands.Cohomology
