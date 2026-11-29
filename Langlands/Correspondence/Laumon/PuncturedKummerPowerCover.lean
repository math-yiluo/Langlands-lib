import Langlands.Correspondence.Laumon.ArithmeticFourierPuncturedPlane
import Langlands.Correspondence.Laumon.KummerRootMaps

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "A" => affineLine k
local notation "U" => fourierPuncturedLine k
local notation "j" => puncturedLineInclusion k
local notation "a" => puncturedCoordinate k

private def affineLineUnitMap {X : Over Specₖ} (r : Γ(X.left, ⊤)ˣ) : X.left ⟶ A :=
  AffineSpace.homOfVector X.hom (fun _ : PUnit.{u + 1} ↦ (r : Γ(X.left, ⊤)))

private theorem affineLineUnitMap_appTop {X : Over Specₖ} (r : Γ(X.left, ⊤)ˣ) :
    (affineLineUnitMap k r).appTop (lineCoordinate k) = (r : Γ(X.left, ⊤)) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private def puncturedUnitMap {X : Over Specₖ} (r : Γ(X.left, ⊤)ˣ) :
    X.left ⟶ ((A).basicOpen (lineCoordinate k)).toScheme :=
  IsOpenImmersion.lift j (affineLineUnitMap k r) (by
    change Set.range (affineLineUnitMap k r) ⊆ Set.range ((A).basicOpen (lineCoordinate k)).ι
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    change y ∈ affineLineUnitMap k r ⁻¹ᵁ ((A).basicOpen (lineCoordinate k))
    rw [Scheme.preimage_basicOpen_top, affineLineUnitMap_appTop, Scheme.basicOpen_of_isUnit _ r.isUnit]
    trivial)

private theorem puncturedUnitMap_comp {X : Over Specₖ} (r : Γ(X.left, ⊤)ˣ) :
    puncturedUnitMap k r ≫ j = affineLineUnitMap k r :=
  IsOpenImmersion.lift_fac _ _ _

/-- A unit section on a scheme over `k` defines its map to the punctured line. -/
def puncturedLineHomOfUnit {X : Over Specₖ} (r : Γ(X.left, ⊤)ˣ) : X ⟶ U :=
  Over.homMk (puncturedUnitMap k r) (by
    change puncturedUnitMap k r ≫ j ≫ A ↘ Specₖ = X.hom
    rw [← Category.assoc, puncturedUnitMap_comp]
    exact AffineSpace.homOfVector_over _ _)

theorem puncturedLineHomOfUnit_appTop {X : Over Specₖ} (r : Γ(X.left, ⊤)ˣ) :
    (puncturedLineHomOfUnit k r).left.appTop a = (r : Γ(X.left, ⊤)) := by
  change (puncturedUnitMap k r).appTop ((j).appTop (lineCoordinate k)) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, puncturedUnitMap_comp,
    affineLineUnitMap_appTop]

theorem puncturedLine_hom_ext {X : Over Specₖ} {f g : X ⟶ U}
    (h : f.left.appTop a = g.left.appTop a) : f = g := by
  apply Over.OverMorphism.ext
  let i : (U).left ⟶ A := (fourierPuncturedInclusion k).left
  have : Mono i := inferInstanceAs (Mono (fourierPuncturedInclusion k).left)
  apply (cancel_mono i).1
  apply AffineSpace.hom_ext
  · have hi : i ≫ A ↘ Specₖ = (U).hom := rfl
    rw [Category.assoc, Category.assoc, hi]
    exact f.w.trans g.w.symm
  · rintro ⟨⟩
    change (f.left ≫ i).appTop (lineCoordinate k) = (g.left ≫ i).appTop (lineCoordinate k)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
    exact h

variable (n : ℕ)

private def coordinateUnit : Γ((U).left, ⊤)ˣ := (gmCoordinate_isUnit k).unit

private theorem coordinateUnit_coe : (coordinateUnit k : Γ((U).left, ⊤)) = a :=
  (gmCoordinate_isUnit k).unit_spec

/-- The `n`-th power map on the arithmetic punctured line. -/
def puncturedLinePower : U ⟶ U :=
  puncturedLineHomOfUnit k (coordinateUnit k ^ n)

theorem puncturedLinePower_appTop : (puncturedLinePower k n).left.appTop a = a ^ n := by
  rw [puncturedLinePower, puncturedLineHomOfUnit_appTop, Units.val_pow_eq_pow_val, coordinateUnit_coe]

private abbrev puncturedRootProjection := (U).left.kummerCoverπ n a
private abbrev puncturedRootValue := Scheme.kummerRootSection (U).left n a

local notation "π" => puncturedRootProjection k n
local notation "ρ" => puncturedRootValue k n

/-- The Kummer root cover of the punctured coordinate, over `k`. -/
abbrev puncturedKummerCoverOver : Over Specₖ := Over.mk (π ≫ (U).hom)

local notation "C" => puncturedKummerCoverOver k n

def puncturedKummerCoverProjection : C ⟶ U := Over.homMk π rfl

section Root

variable [NeZero n]

/-- The tautological root gives the punctured coordinate on the covering line. -/
def puncturedKummerCoverRoot : C ⟶ U :=
  puncturedLineHomOfUnit k
    (IsUnit.unit (show IsUnit ρ by
      apply (isUnit_pow_iff (NeZero.ne n)).mp
      rw [Scheme.kummerRootSection_pow]
      exact (gmCoordinate_isUnit k).map (π).appTop.hom))

theorem puncturedKummerCoverRoot_appTop :
    (puncturedKummerCoverRoot k n).left.appTop a = ρ :=
  (puncturedLineHomOfUnit_appTop k _).trans (IsUnit.unit_spec _)

theorem puncturedKummerCoverRoot_comp_power :
    puncturedKummerCoverRoot k n ≫ puncturedLinePower k n = puncturedKummerCoverProjection k n := by
  apply puncturedLine_hom_ext
  rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, puncturedLinePower_appTop,
    map_pow, puncturedKummerCoverRoot_appTop, Scheme.kummerRootSection_pow]
  rfl

end Root

private def puncturedKummerCoverLift : U ⟶ C :=
  Over.homMk (Scheme.kummerCoverLift (puncturedLinePower k n).left a
    (puncturedLinePower_appTop k n).symm) (by
      change Scheme.kummerCoverLift (puncturedLinePower k n).left a
        (puncturedLinePower_appTop k n).symm ≫ π ≫ (U).hom = (U).hom
      rw [Scheme.kummerCoverLift_comp_π_assoc, Over.w])

private theorem puncturedKummerCoverLift_comp_projection :
    puncturedKummerCoverLift k n ≫ puncturedKummerCoverProjection k n = puncturedLinePower k n :=
  Over.OverMorphism.ext (Scheme.kummerCoverLift_comp_π _ _ _)

private theorem puncturedKummerCoverLift_appTop :
    (puncturedKummerCoverLift k n).left.appTop ρ = a :=
  Scheme.kummerCoverLift_appTop_root _ _ _

/-- Under its tautological coordinate the covering scheme is a punctured line,
and the cover map is the `n`-th power map. -/
def puncturedKummerCoverIso [NeZero n] : C ≅ U where
  hom := puncturedKummerCoverRoot k n
  inv := puncturedKummerCoverLift k n
  hom_inv_id := by
    apply Over.OverMorphism.ext
    apply Scheme.kummerCover_hom_ext
    · have h : (puncturedKummerCoverRoot k n ≫ puncturedKummerCoverLift k n) ≫
          puncturedKummerCoverProjection k n = (𝟙 C) ≫ puncturedKummerCoverProjection k n := by
        rw [Category.assoc, puncturedKummerCoverLift_comp_projection,
          puncturedKummerCoverRoot_comp_power, Category.id_comp]
      exact congrArg Over.Hom.left h
    · rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        puncturedKummerCoverLift_appTop, puncturedKummerCoverRoot_appTop, Over.id_left,
        Scheme.Hom.id_appTop]
      rfl
  inv_hom_id := by
    apply puncturedLine_hom_ext
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      puncturedKummerCoverRoot_appTop, puncturedKummerCoverLift_appTop, Over.id_left,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]

end Langlands.Henniart.Laumon
