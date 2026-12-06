import Langlands.Cohomology.DiscreteProductModuleSheafScalars
import Langlands.Cohomology.TopologicalCohomologyPullback

/-! # Transport of replicated module sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

namespace Langlands.Cohomology.DiscreteProductModuleSheaf

variable {X Y X' Y' : TopCat.{u}} {I : Type u}
  [TopologicalSpace I] [DiscreteTopology I] [Finite I]
  (e : X ≃ₜ I × Y) (e' : X' ≃ₜ I × Y') (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "dir(" f ")" => TopCat.Sheaf.pushforward Mod f

private abbrev copies {Z T : TopCat.{u}} (b : Z ≃ₜ I × T) (F : T.Sheaf Mod) :
    Discrete I ⥤ Z.Sheaf Mod :=
  Discrete.functor fun j => (dir(copyInclusion b j)).obj F

/-- The projection of the replicated sheaf to the direct image from a copy. -/
def replicatedSheafProjection (F : Y.Sheaf Mod) (j : I) :
    replicatedSheaf e R F ⟶ (dir(copyInclusion e j)).obj F :=
  limit.π (copies R e F) ⟨j⟩

variable {f : X ⟶ X'} {g : Y ⟶ Y'}
  (h : ∀ j, g ≫ copyInclusion e' j = copyInclusion e j ≫ f)
  {F : Y.Sheaf Mod} {F' : Y'.Sheaf Mod} (a : F' ⟶ (dir(g)).obj F)

private def copyPushforwardMap (j : I) :
    (dir(copyInclusion e' j)).obj F' ⟶ (dir(f)).obj ((dir(copyInclusion e j)).obj F) :=
  (dir(copyInclusion e' j)).map a ≫ eqToHom (congrArg (fun k => (dir(k)).obj F) (h j))

/-- A coefficient morphism into a direct image on the factor induces the same
map on each copy in the product. -/
def replicatedSheafPushforwardMap :
    replicatedSheaf e' R F' ⟶ (dir(f)).obj (replicatedSheaf e R F) :=
  lim.map (Discrete.natTrans (fun j => copyPushforwardMap e e' R h a j.as) :
    copies R e' F' ⟶ copies R e F ⋙ dir(f)) ≫ (preservesLimitIso (dir(f)) (copies R e F)).inv

/-- The transported morphism is characterized by its maps into the copies. -/
@[reassoc]
theorem replicatedSheafPushforwardMap_projection (j : I) :
    replicatedSheafPushforwardMap e e' R h a ≫ (dir(f)).map (replicatedSheafProjection e R F j) =
      replicatedSheafProjection e' R F' j ≫ (dir(copyInclusion e' j)).map a ≫
        eqToHom (congrArg (fun k => (dir(k)).obj F) (h j)) := by
  rw [replicatedSheafPushforwardMap, Category.assoc, replicatedSheafProjection,
    preservesLimitIso_inv_π, lim_map, limMap_π]
  rfl

section Scalars

variable {S : Type u} [CommRing S] (φ : R →+* S)

set_option hygiene false in
local notation "res(" Z ")" => Langlands.Sheaf.RestrictScalarsSheaf.functor (X := Z) φ
set_option hygiene false in
local notation "dirS(" f ")" => TopCat.Sheaf.pushforward (ModuleCat.{u} S) f

private theorem scalarMap_projection {B : Y.Sheaf (ModuleCat.{u} S)}
    (v : F ⟶ (res(Y)).obj B) (j : I) :
    replicatedSheafScalarMap e φ v ≫ (res(X)).map (replicatedSheafProjection e S B j) =
      replicatedSheafProjection e R F j ≫ (dir(copyInclusion e j)).map v := by
  apply ObjectProperty.hom_ext
  ext1
  funext O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  have h := replicatedSheafScalarMap_sections e φ v O.unop s j
  rw [replicatedSheafSectionsIso_hom_apply, replicatedSheafSectionsIso_hom_apply] at h
  exact h

private theorem scalarMap_eqToHom {Z T : TopCat.{u}} {a b : Z ⟶ T}
    (h : a = b) (B : Z.Sheaf (ModuleCat.{u} S)) :
    (res(T)).map (eqToHom (congrArg (fun k => (dirS(k)).obj B) h)) =
      eqToHom (congrArg (fun k => (dir(k)).obj ((res(Z)).obj B)) h) := by
  subst b
  simp
  rfl

private theorem eqToHom_pushforward_map {Z T : TopCat.{u}} {a b : Z ⟶ T}
    (h : a = b) {B C : Z.Sheaf Mod} (r : B ⟶ C) :
    eqToHom (congrArg (fun k => (dir(k)).obj B) h) ≫ (dir(b)).map r =
      (dir(a)).map r ≫ eqToHom (congrArg (fun k => (dir(k)).obj C) h) := by
  subst b
  simp

/-- Scalar restriction and transport of coefficient morphisms across labelled
copies respect a commutative square on the factors. -/
theorem replicatedSheafScalarMap_pushforward {B : Y.Sheaf (ModuleCat.{u} S)}
    {B' : Y'.Sheaf (ModuleCat.{u} S)} (b : B' ⟶ (dirS(g)).obj B)
    (v : F ⟶ (res(Y)).obj B) (v' : F' ⟶ (res(Y')).obj B')
    (hv : v' ≫ (res(Y')).map b = a ≫ (dir(g)).map v) :
    replicatedSheafScalarMap e' φ v' ≫ (res(X')).map (replicatedSheafPushforwardMap e e' S h b) =
      replicatedSheafPushforwardMap e e' R h a ≫ (dir(f)).map (replicatedSheafScalarMap e φ v) := by
  apply (isLimitOfPreserves (res(X) ⋙ dir(f)) (limit.isLimit (copies S e B))).hom_ext
  rintro ⟨j⟩
  let π := replicatedSheafProjection e S B j
  let π' := replicatedSheafProjection e' S B' j
  let πR := replicatedSheafProjection e R F j
  let πR' := replicatedSheafProjection e' R F' j
  let ij := copyInclusion e j
  let ij' := copyInclusion e' j
  let E := eqToHom (congrArg (fun k => (dir(k)).obj ((res(Y)).obj B)) (h j))
  let ES := eqToHom (congrArg (fun k => (dirS(k)).obj B) (h j))
  let ER := eqToHom (congrArg (fun k => (dir(k)).obj F) (h j))
  let aj := replicatedSheafPushforwardMap e e' R h a
  let bj := replicatedSheafPushforwardMap e e' S h b
  let vj := replicatedSheafScalarMap e φ v
  let vj' := replicatedSheafScalarMap e' φ v'
  change (vj' ≫ (res(X')).map bj) ≫ (dir(f)).map ((res(X)).map π) =
    (aj ≫ (dir(f)).map vj) ≫ (dir(f)).map ((res(X)).map π)
  have hL : (res(X')).map bj ≫ (dir(f)).map ((res(X)).map π) =
      (res(X')).map (π' ≫ (dirS(ij')).map b ≫ ES) := by
    change (res(X')).map bj ≫ (res(X')).map ((dirS(f)).map π) = _
    rw [← Functor.map_comp, replicatedSheafPushforwardMap_projection]
  have hR : aj ≫ (dir(f)).map vj ≫ (dir(f)).map ((res(X)).map π) =
      πR' ≫ (dir(ij')).map a ≫ ER ≫ (dir(f)).map ((dir(ij)).map v) := by
    rw [← Functor.map_comp, scalarMap_projection, Functor.map_comp,
      ← Category.assoc, replicatedSheafPushforwardMap_projection]
    simp only [Category.assoc]
    rfl
  rw [Category.assoc, Category.assoc, hL, hR]
  simp only [Functor.map_comp]
  rw [← Category.assoc vj', scalarMap_projection]
  change (πR' ≫ (dir(ij')).map v') ≫
      (dir(ij')).map ((res(Y')).map b) ≫ (res(X')).map ES =
    πR' ≫ (dir(ij')).map a ≫ ER ≫ (dir(ij ≫ f)).map v
  have hE : (res(X')).map ES = E := scalarMap_eqToHom R φ (h j) B
  have hER : ER ≫ (dir(ij ≫ f)).map v = (dir(g ≫ ij')).map v ≫ E :=
    eqToHom_pushforward_map R (h j) v
  rw [hE, hER, Category.assoc, ← Functor.map_comp_assoc, hv,
    Functor.map_comp, Category.assoc]
  rfl

end Scalars

open TopologicalDerivedSections

private theorem cohomologyPushforwardMap_congr {Z T : TopCat.{u}} {a b : Z ⟶ T}
    (h : a = b) (n : ℕ) {A : T.Sheaf Mod} {B : Z.Sheaf Mod} (r : A ⟶ (dir(a)).obj B) :
    cohomologyPushforwardMap R a n r = cohomologyPushforwardMap R b n
      (r ≫ eqToHom (congrArg (fun k => (dir(k)).obj B) h)) := by
  subst b
  simp

/-- Cohomology transport to a labelled copy is pullback on that factor
after the corresponding projection. -/
theorem cohomologyReplicatedSheafPushforwardMap_projection (n : ℕ) (j : I) :
    cohomologyPushforwardMap R f n (replicatedSheafPushforwardMap e e' R h a) ≫
        cohomologyPushforwardMap R (copyInclusion e j) n (replicatedSheafProjection e R F j) =
      cohomologyPushforwardMap R (copyInclusion e' j) n (replicatedSheafProjection e' R F' j) ≫
        cohomologyPushforwardMap R g n a := by
  rw [cohomologyPushforwardMap_comp, cohomologyPushforwardMap_comp,
    replicatedSheafPushforwardMap_projection, ← Category.assoc]
  exact (cohomologyPushforwardMap_congr R (h j) n _).symm

end Langlands.Cohomology.DiscreteProductModuleSheaf
