import Langlands.AlgebraicGeometry.CartierBoundaryResidueDimension
import Langlands.AlgebraicGeometry.SmoothFieldCartierBoundary
import Langlands.GroupScheme.RationalGroupTranslation

/-! # A divisorial valuation in the domain of boundary translation -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.MonObj

noncomputable section

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

private theorem normalStalks_of_smooth_over_normal_integral {X Y : Scheme.{u}}
    [IsIntegral Y] (f : X ⟶ Y) [Smooth f]
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) :
    HasNormalStalks X := by
  intro x
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := f x) trivial
  have : Nonempty U := ⟨⟨f x, hx⟩⟩
  have : IsDomain Γ(Y, U) := inferInstance
  have : IsIntegrallyClosed Γ(Y, U) :=
    Scheme.isIntegrallyClosed_of_isIntegrallyClosed_stalk_of_mem U (fun y _ ↦ hn y)
  let V := f ⁻¹ᵁ U
  let a : V.toScheme ⟶ Spec Γ(Y, U) := (f ∣_ U) ≫ hU.isoSpec.hom
  have : Smooth a := inferInstanceAs (Smooth ((f ∣_ U) ≫ hU.isoSpec.hom))
  let w : V := ⟨x, hx⟩
  have h := smoothNormalDomainStalks Γ(Y, U) a inferInstance w
  let e := (asIso (V.ι.stalkMap w)).commRingCatIsoToRingEquiv
  let := h.1
  exact ⟨Function.Injective.isDomain e e.injective, h.2.of_equiv e.symm⟩

/-- The maximal translation commutes with the structure morphisms to the field. -/
theorem maximalCompactificationTranslation_over {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (c : Compactification G.X.hom)
    [IsIntegral (pullback G.X.hom c.g)] :
    let t := maximalCompactificationTranslation G c
    t.hom ≫ c.g = t.domain.ι ≫ pullback.snd G.X.hom c.g ≫ c.g := by
  let r := compactificationTranslation G c
  let S := Spec (CommRingCat.of k)
  let : (pullback G.X.hom c.g).Over S := ⟨pullback.snd G.X.hom c.g ≫ c.g⟩
  let : c.Z.Over S := ⟨c.g⟩
  have : IsProper c.g := c.isProper
  have : c.Z.IsSeparated := ⟨by rw [← terminal.comp_from c.g]; infer_instance⟩
  have : S.IsSeparated := inferInstanceAs ((Spec (CommRingCat.of k)).IsSeparated)
  have : r.IsOver S := Scheme.PartialMap.isOver_iff.mpr (compactificationTranslation_over G c)
  have ht : r.toRationalMap.toPartialMap.IsOver S := inferInstance
  exact Scheme.PartialMap.isOver_iff.mp ht

/-- The maximal domain of translation contains a discrete valuation point
mapping into the boundary and losing at most one residue transcendence degree. -/
def DivisorialGroupTranslationStatement : Prop :=
  ∀ {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [Smooth G.X.hom] [ConnectedSpace G.X.left]
    (d : SmoothFieldCartierBoundaryCompactification G.X.hom), ¬ IsProper G.X.hom →
    let c := d.val
    let : IsIntegral c.Z := d.property.1
    let : IsIntegral (pullback G.X.hom c.g) := compactificationTranslationSource_integral G c
    let t := maximalCompactificationTranslation G c
    let : IsIntegral t.domain.toScheme :=
      have : Nonempty t.domain.toScheme := t.dense_domain.nonempty.to_subtype
      isIntegral_of_isOpenImmersion t.domain.ι
    ∃ x : t.domain, IsDiscreteValuationRing (t.domain.toScheme.presheaf.stalk x) ∧
      t.hom x ∉ c.i.opensRange ∧
      Scheme.residueFieldTrdeg (t.hom ≫ c.g) (genericPoint t.domain.toScheme) ≤
        Scheme.residueFieldTrdeg (t.hom ≫ c.g) x + 1

/-- Pull back the Cartier boundary and choose a height-one point with large residue field. -/
theorem exists_divisorialBoundaryTranslation : DivisorialGroupTranslationStatement.{u} := by
  intro k _ G _ _ d hp
  let c := d.val
  let Y := pullback G.X.hom c.g
  let π := pullback.snd G.X.hom c.g
  have : IsIntegral c.Z := d.property.1
  have : IsIntegral Y := compactificationTranslationSource_integral G c
  let r := compactificationTranslation G c
  let t := maximalCompactificationTranslation G c
  have : Nonempty t.domain.toScheme := t.dense_domain.nonempty.to_subtype
  have : IsIntegral t.domain.toScheme := isIntegral_of_isOpenImmersion t.domain.ι
  change ∃ x : t.domain, IsDiscreteValuationRing (t.domain.toScheme.presheaf.stalk x) ∧
    t.hom x ∉ c.i.opensRange ∧
    Scheme.residueFieldTrdeg (t.hom ≫ c.g) (genericPoint t.domain.toScheme) ≤
      Scheme.residueFieldTrdeg (t.hom ≫ c.g) x + 1
  have : IsProper c.g := c.isProper
  have : IsLocallyNoetherian c.Z := LocallyOfFiniteType.isLocallyNoetherian c.g
  have : Smooth π := inferInstanceAs (Smooth (pullback.snd G.X.hom c.g))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨I, hI, hIopen⟩ := d.property.2.2.2
  let J := I.comap π
  have hJ : J.IsInvertible := hI.comap_of_flat π
  have hne : (J.support : Set Y).Nonempty := by
    obtain ⟨z, hz, _⟩ := exists_boundary_height_one_of_not_proper d hp
    let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X := 1
    let a : c.Z ⟶ Y := pullback.lift (c.g ≫ e.left) (𝟙 c.Z) (by
      rw [Category.assoc, Over.w e]
      change c.g ≫ 𝟙 _ = 𝟙 _ ≫ c.g
      simp)
    refine ⟨a z, ?_⟩
    change a z ∈ (I.comap π).support
    rw [Scheme.IdealSheafData.support_comap]
    change (a ≫ π) z ∈ I.support
    rw [pullback.lift_snd]
    change z ∈ I.support
    rw [← hIopen] at hz
    exact not_not.mp hz
  obtain ⟨y, hyJ, hyDim, hyTrdeg⟩ := cartierBoundaryResidueDimension (π ≫ c.g) J hJ hne
  have hyNorm : IsIntegrallyClosed (Y.presheaf.stalk y) :=
    (normalStalks_of_smooth_over_normal_integral π d.property.2.2.1 y).2
  have hy : y ∈ t.domain :=
    rationalMapDivisorExtension (π ≫ c.g) c.g r y
      (compactificationTranslation_over G c) hyNorm hyDim.le
  let x : t.domain := ⟨y, hy⟩
  have hDVR : IsDiscreteValuationRing (Y.presheaf.stalk y) :=
    isDiscreteValuationRing_stalk_of_normal_height_one y hyNorm hyDim
  have : IsDiscreteValuationRing (Y.presheaf.stalk (t.domain.ι x)) := hDVR
  let e := (asIso (t.domain.ι.stalkMap x)).commRingCatIsoToRingEquiv
  have hDVR' : IsDiscreteValuationRing (t.domain.toScheme.presheaf.stalk x) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have hyBound : π y ∈ I.support := by
    change y ∈ (I.comap π).support at hyJ
    rw [Scheme.IdealSheafData.support_comap] at hyJ
    exact hyJ
  have htBound : t.hom x ∉ c.i.opensRange := fun h ↦
    (show π y ∉ I.support.compl from not_not_intro hyBound)
      (hIopen.symm ▸ (compactificationTranslation_preserves_boundary G c x).mp h)
  refine ⟨x, hDVR', htBound, ?_⟩
  have h := (maximalCompactificationTranslation_over G c).symm
  have hgen := residueFieldTrdeg_eq_of_fieldOpenImmersion (t.hom ≫ c.g)
    (π ≫ c.g) t.domain.ι h (genericPoint t.domain.toScheme)
  rw [genericPoint_eq_of_isOpenImmersion] at hgen
  have hxtr := residueFieldTrdeg_eq_of_fieldOpenImmersion (t.hom ≫ c.g)
    (π ≫ c.g) t.domain.ι h x
  rw [← hgen, ← hxtr]
  exact hyTrdeg

end Langlands.GroupScheme
