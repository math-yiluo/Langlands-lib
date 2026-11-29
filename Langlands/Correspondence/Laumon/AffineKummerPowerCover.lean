import Langlands.Correspondence.Laumon.PuncturedKummerPowerCover

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "A" => fourierLine k
local notation "U" => fourierPuncturedLine k
local notation "j" => fourierPuncturedInclusion k
local notation "i" => fourierOrigin k
private abbrev affineCoordinateOver : Γ((A).left, ⊤) := lineCoordinate k

local notation "x" => affineCoordinateOver k

private def affineLineHomOfSection {Z : Over Specₖ} (r : Γ(Z.left, ⊤)) : Z ⟶ A :=
  Over.homMk (AffineSpace.homOfVector Z.hom (fun _ : PUnit.{u + 1} ↦ r))
    (AffineSpace.homOfVector_over _ _)

private theorem affineLineHomOfSection_appTop {Z : Over Specₖ} (r : Γ(Z.left, ⊤)) :
    (affineLineHomOfSection k r).left.appTop x = r :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private theorem affineLine_hom_ext {Z : Over Specₖ} {a b : Z ⟶ A}
    (h : a.left.appTop x = b.left.appTop x) : a = b := by
  apply Over.OverMorphism.ext
  apply AffineSpace.hom_ext
  · exact a.w.trans b.w.symm
  · rintro ⟨⟩
    exact h

variable (n : ℕ)

/-- The extension of the punctured power map to the affine line. -/
def affineLinePower : A ⟶ A := affineLineHomOfSection k (x ^ n)

theorem affineLinePower_appTop : (affineLinePower k n).left.appTop x = x ^ n :=
  affineLineHomOfSection_appTop k _

theorem puncturedLinePower_comp_inclusion :
    puncturedLinePower k n ≫ j = j ≫ affineLinePower k n := by
  apply affineLine_hom_ext
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rw [affineLinePower_appTop, map_pow]
  exact puncturedLinePower_appTop k n

theorem isPullback_puncturedLinePower [NeZero n] :
    IsPullback (puncturedLinePower k n) j j (affineLinePower k n) := by
  have h := puncturedLinePower_comp_inclusion k n
  apply IsPullback.of_map (Over.forget Specₖ) h
  apply IsOpenImmersion.isPullback _ _ _ _ (congrArg Over.Hom.left h.symm)
  change (affineLinePower k n).left ⁻¹ᵁ ((((A).left).basicOpen x).ι).opensRange =
    ((((A).left).basicOpen x).ι).opensRange
  rw [Scheme.Opens.opensRange_ι, Scheme.preimage_basicOpen_top, affineLinePower_appTop]
  exact Scheme.basicOpen_pow (A).left (f := x) (Nat.pos_of_ne_zero (NeZero.ne n))

theorem affineLinePower_comp_origin [NeZero n] : i ≫ affineLinePower k n = i := by
  apply affineLine_hom_ext
  have h : (i).left.appTop x = 0 := AffineSpace.zeroSection_appTop_coord _ _ PUnit.unit
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineLinePower_appTop,
    map_pow, h, zero_pow (NeZero.ne n)]

private abbrev affineRootProjection := (A).left.kummerCoverπ n x
private abbrev affineRootSection := Scheme.kummerRootSection (A).left n x

local notation "π" => affineRootProjection k n
local notation "ρ" => affineRootSection k n

private abbrev affineRootOver : Over Specₖ := Over.mk (π ≫ (A).hom)

local notation "C" => affineRootOver k n

private def affineRootProjectionOver : C ⟶ A := Over.homMk π rfl

private def affineRootMap : C ⟶ A := affineLineHomOfSection k ρ

private theorem affineRootMap_appTop :
    (affineRootMap k n).left.appTop x = ρ :=
  affineLineHomOfSection_appTop k _

private theorem affineRootMap_comp_power :
    affineRootMap k n ≫ affineLinePower k n = affineRootProjectionOver k n := by
  apply affineLine_hom_ext
  rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineLinePower_appTop,
    map_pow, affineRootMap_appTop, Scheme.kummerRootSection_pow]
  rfl

private def affineRootLift : A ⟶ C :=
  Over.homMk (Scheme.kummerCoverLift (affineLinePower k n).left x
    (affineLinePower_appTop k n).symm) (by
      change Scheme.kummerCoverLift (affineLinePower k n).left x
        (affineLinePower_appTop k n).symm ≫ π ≫ (A).hom = (A).hom
      rw [Scheme.kummerCoverLift_comp_π_assoc, Over.w])

private theorem affineRootLift_comp_projection :
    affineRootLift k n ≫ affineRootProjectionOver k n = affineLinePower k n :=
  Over.OverMorphism.ext (Scheme.kummerCoverLift_comp_π _ _ _)

private theorem affineRootLift_appTop : (affineRootLift k n).left.appTop ρ = x :=
  Scheme.kummerCoverLift_appTop_root _ _ _

private def affineRootIso : C ≅ A where
  hom := affineRootMap k n
  inv := affineRootLift k n
  hom_inv_id := by
    apply Over.OverMorphism.ext
    apply Scheme.kummerCover_hom_ext
    · have h : (affineRootMap k n ≫ affineRootLift k n) ≫ affineRootProjectionOver k n =
          (𝟙 C) ≫ affineRootProjectionOver k n := by
        rw [Category.assoc, affineRootLift_comp_projection, affineRootMap_comp_power, Category.id_comp]
      exact congrArg Over.Hom.left h
    · rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineRootLift_appTop,
        affineRootMap_appTop, Over.id_left, Scheme.Hom.id_appTop]
      rfl
  inv_hom_id := by
    apply affineLine_hom_ext
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineRootMap_appTop,
      affineRootLift_appTop, Over.id_left, Scheme.Hom.id_appTop, CommRingCat.id_apply]

instance [NeZero n] : IsFinite (affineLinePower k n).left := by
  have hπ : IsFinite (affineRootProjectionOver k n).left := by
    have := Scheme.isFinite_kummerStructureMap (Y := (A).left) (n := n) (f := x)
    change IsFinite (pullback.fst _ _)
    infer_instance
  let e := affineRootIso k n
  have h : e.inv ≫ affineRootProjectionOver k n = affineLinePower k n :=
    affineRootLift_comp_projection k n
  rw [← h, Over.comp_left]
  infer_instance

end Langlands.Henniart.Laumon
