import Langlands.AlgebraicGeometry.PullbackFiniteLocalBasisRankProof
import Langlands.GroupScheme.TorsorCartierPatch

/-! # Restriction of vector bundles along a Cartier square -/

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace Langlands.AlgebraicGeometry.BundlePatch

set_option backward.isDefEq.respectTransparency false

/-- Sheaves of modules admitting local bases with finite index sets.
The rank may vary. -/
def finiteLocallyFree (S : Scheme.{u}) : ObjectProperty S.Modules :=
  fun M => ∃ q : SheafOfModules.LocalGeneratorsData.{u} M, q.IsLocallyFreeData ∧ q.IsFiniteType

/-- Vector bundles with all linear maps. -/
abbrev Bundle (S : Scheme.{u}) := (finiteLocallyFree S).FullSubcategory

variable {S T : Scheme.{u}}

/-- The module pullback restricted to vector bundles. -/
def pull (f : T ⟶ S) : Bundle S ⥤ Bundle T :=
  (finiteLocallyFree T).lift ((finiteLocallyFree S).ι ⋙ pullback f)
    fun M => (Langlands.Scheme.Modules.pullbackFiniteLocalBasisRank T S f M.obj).1 M.property

variable {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)

/-- Comparison arrows on the overlap, with arbitrary sheaves on the two pieces. -/
abbrev Comparison := Comma (pullback i.left) (pullback j.left)

/-- A pair of vector bundles identified over the overlap. -/
def patchingDatum : ObjectProperty (Comparison i j) :=
  fun x => finiteLocallyFree U.left x.left ∧ finiteLocallyFree D.left x.right ∧ IsIso x.hom

/-- Compatible linear maps are the morphisms of patching data. -/
abbrev Patch := (patchingDatum i j).FullSubcategory

/-- The two restrictions to the overlap are canonically isomorphic. -/
def overlapIso :
    pullback U.hom ⋙ pullback i.left ≅ pullback D.hom ⋙ pullback j.left :=
  pullbackComp i.left U.hom ≪≫ pullbackCongr ((Over.w i).trans (Over.w j).symm) ≪≫
    (pullbackComp j.left D.hom).symm

/-- Pull a module sheaf back to the pieces and compare their restrictions. -/
def compareModules : S.Modules ⥤ Comparison i j where
  obj M := ⟨(pullback U.hom).obj M, (pullback D.hom).obj M, (overlapIso i j).hom.app M⟩
  map f := ⟨(pullback U.hom).map f, (pullback D.hom).map f, (overlapIso i j).hom.naturality f⟩
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- Restriction on vector bundles and all linear maps, including noninvertible maps. -/
def restrict : Bundle S ⥤ Patch i j :=
  (patchingDatum i j).lift ((finiteLocallyFree S).ι ⋙ compareModules i j) fun M =>
    ⟨((pull U.hom).obj M).property, ((pull D.hom).obj M).property,
      inferInstanceAs (IsIso ((overlapIso i j).hom.app M.obj))⟩

/-- Beauville–Laszlo gluing of finite locally free module sheaves on a Cartier square. -/
def CartierStatement : Prop :=
  ∀ {S : Scheme.{u}} (I : S.IdealSheafData) {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D),
    GroupScheme.FppfTorsor.IsCartierPatch I i j → (restrict i j).IsEquivalence

end Langlands.AlgebraicGeometry.BundlePatch
