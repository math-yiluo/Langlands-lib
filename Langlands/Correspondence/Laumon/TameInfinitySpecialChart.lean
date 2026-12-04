import Langlands.Correspondence.Laumon.TameInfinityChartOpen

/-!
# The punctured special chart of the tame infinity chart

The geometric special fibre of the strict tame chart is the affine line over the strict
residue field, and its chosen origin is the zero section. A point of this special fibre away
from the origin therefore lies over the open `t ≠ 0`, so the spectrum of a field at such a
point lifts to the special fibre of the punctured chart. That special fibre maps into the open
of the compactified Fourier chart lying over the punctured affine source line.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "rS" => endTrait k FourierEnd.dualInfinity
local notation "K₀" => Spec (CommRingCat.of k)
local notation "p" => tameInfinityProjection k
local notation "p∞" => infiniteFourierProjection k
local notation "b∞" => infiniteFourierTargetTrait k
local notation "q" => fourierTraitProjection p∞ b∞
local notation "rι" => endStrictRingHom k
local notation "fₐ" => ProjectiveLine.affineChart K₀
local notation "U" => tameInfinityPuncturedOpen k
local notation "v" => Scheme.Opens.ι U
local notation "pU" => v ≫ p
local notation "v∞" => v ≫ tameInfinityToInfiniteChart k
local notation "F₀" => Spec (CommRingCat.of (strictResidueRing k))
local notation "b₀" => strictTraitSpecialPoint k ≫ Spec.map (CommRingCat.ofHom rι)
local notation "q₀" => strictChartSpecialStructure rι p
local notation "i" => pullback.fst (strictChartStructure rι p) (strictTraitSpecialPoint k)
local notation "π" => strictChartProjection rι p
local notation "x" => tameInfinityStrictPoint k

/-- The strict special chart as the affine line over the strict residue field. -/
private def specialChartIso : strictChartSpecial rι p ≅ AffineSpace PUnit F₀ :=
  (isPullback_tameInfinitySpecialChart k).isoIsPullback _ _
    (AffineSpace.isPullback_map (n := PUnit) b₀)

private theorem specialChartIso_comp_chart :
    (specialChartIso k).hom ≫ AffineSpace.map PUnit b₀ = i ≫ π :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

private theorem specialChartIso_comp_base :
    (specialChartIso k).hom ≫ (AffineSpace PUnit F₀ ↘ F₀) = q₀ :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

private theorem strictResidueToBase_comp_endClosedPoint :
    Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ endClosedPoint k = b₀ := by
  have e : CommRingCat.ofHom (endResidue k) ≫ CommRingCat.ofHom (strictResidueBaseHom k) =
      CommRingCat.ofHom rι ≫ CommRingCat.ofHom (strictResidue k) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, strictResidue_comp_endStrictRingHom]
  have e' := congrArg Spec.map e
  rw [Spec.map_comp, Spec.map_comp] at e'
  exact e'

/-- The strict origin lies over the zero section of the arithmetic chart. -/
private theorem strictPoint_comp_chart :
    x ≫ i ≫ π = b₀ ≫ AffineSpace.zeroSection PUnit rS := by
  rw [tameInfinityStrictPoint_comp_chart]
  refine AffineSpace.hom_ext ?_ fun j ↦ ?_
  · simp only [Category.assoc, AffineSpace.homOfVector_over, AffineSpace.zeroSection_over,
      Category.comp_id, strictResidueToBase_comp_endClosedPoint]
  · simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.homOfVector_appTop_coord, AffineSpace.zeroSection_appTop_coord, map_zero]

/-- The strict origin is the zero section of the special chart. -/
private theorem strictPoint_comp_specialChartIso :
    x ≫ (specialChartIso k).hom = AffineSpace.zeroSection PUnit F₀ := by
  refine (AffineSpace.isPullback_map (n := PUnit) b₀).hom_ext ?_ ?_
  · rw [Category.assoc, specialChartIso_comp_chart, strictPoint_comp_chart,
      AffineSpace.zeroSection_comp_map]
  · exact (Category.assoc _ _ _).trans <|
      (congrArg (fun f ↦ x ≫ f) (specialChartIso_comp_base k)).trans <|
        (tameInfinityStrictPoint_comp_structure k).trans
          (AffineSpace.zeroSection_comp_over PUnit F₀).symm

/-- A point of the affine line whose image under a base change map lies off the open `t ≠ 0`
lies on the zero section. -/
private theorem mem_range_zeroSection_of_map_not_mem {S T : Scheme.{u}} (f : S ⟶ T)
    (w : AffineSpace PUnit S)
    (hw : AffineSpace.map PUnit f w ∉
      (AffineSpace PUnit T).basicOpen (AffineSpace.coord T PUnit.unit)) :
    w ∈ Set.range (AffineSpace.zeroSection PUnit S) := by
  rw [AffineSpace.range_zeroSection]
  rintro ⟨⟩ hm
  apply hw
  have hpre : w ∈ AffineSpace.map PUnit f ⁻¹ᵁ
      (AffineSpace PUnit T).basicOpen (AffineSpace.coord T PUnit.unit) := by
    rw [Scheme.preimage_basicOpen_top, AffineSpace.map_appTop_coord]
    exact hm
  exact hpre

private theorem subsingleton_strictResidueSpec : Subsingleton F₀ :=
  let uniq := @PrimeSpectrum.instUnique _ (strictResidueField k)
  ⟨fun a a' ↦ (uniq.uniq a).trans (uniq.uniq a').symm⟩

/-- A point of the strict special chart away from its origin lies in `t ≠ 0`. -/
theorem mem_tameInfinityPuncturedOpen_of_ne
    (z : strictChartSpecial rι p)
    (hz : let := strictResidueField k; z ≠ x (IsLocalRing.closedPoint (strictResidueRing k))) :
    (i ≫ π) z ∈ U := by
  have e1 : (i ≫ π) z = AffineSpace.map PUnit b₀ ((specialChartIso k).hom z) :=
    (congrArg (fun f : strictChartSpecial rι p ⟶ tameInfinityChart k ↦ f z)
      (specialChartIso_comp_chart k)).symm.trans (Scheme.Hom.comp_apply _ _ z)
  by_contra he
  have he' : AffineSpace.map PUnit b₀ ((specialChartIso k).hom z) ∉ U :=
    fun h ↦ he ((congrArg (· ∈ U) e1).mpr h)
  obtain ⟨y, hy⟩ := mem_range_zeroSection_of_map_not_mem b₀ ((specialChartIso k).hom z) he'
  have hy' : (specialChartIso k).hom (x y) = (specialChartIso k).hom z :=
    (Scheme.Hom.comp_apply _ _ y).symm.trans
      ((congrArg (fun f : F₀ ⟶ AffineSpace PUnit F₀ ↦ f y)
        (strictPoint_comp_specialChartIso k)).trans hy)
  have hxz : x y = z := (specialChartIso k).hom.isOpenEmbedding.injective hy'
  exact hz (hxz.symm.trans (congrArg x ((subsingleton_strictResidueSpec k).elim y _)))

local notation "sU" => strictChartSpecialMap rι v (rfl : v ≫ p = pU)
local notation "iU" => pullback.fst (strictChartStructure rι pU) (strictTraitSpecialPoint k)

/-- The special fibre of the punctured chart is the base change of the special fibre of the
tame chart. -/
private theorem isPullback_puncturedSpecial :
    IsPullback iU sU (strictChartMap rι v (rfl : v ≫ p = pU)) i := by
  have s : IsPullback (sU ≫ pullback.snd (strictChartStructure rι p) (strictTraitSpecialPoint k))
      iU (strictTraitSpecialPoint k)
      (strictChartMap rι v (rfl : v ≫ p = pU) ≫ strictChartStructure rι p) := by
    rw [strictChartSpecialMap_point, strictChartMap_structure]
    exact (IsPullback.of_hasPullback _ _).flip
  exact (IsPullback.of_right s (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (strictChartStructure rι p) (strictTraitSpecialPoint k)).flip).flip

private theorem opensRange_puncturedSpecial : (sU).opensRange = (i ≫ π) ⁻¹ᵁ U := by
  have sq := ((isPullback_puncturedSpecial k).paste_horiz
    (isPullback_strictChartMap rι v (rfl : v ≫ p = pU)).flip).flip
  exact (opensRange_eq_preimage_of_isPullback sq).trans
    (congrArg (fun W ↦ (i ≫ π) ⁻¹ᵁ W) (Scheme.Opens.opensRange_ι U))

/-- A geometric special point away from the origin lifts to the punctured chart. -/
def tameInfinityPuncturedSpecialPoint {F : Type u} [Field F]
    (w : Spec (.of F) ⟶ strictChartSpecial rι p)
    (hw : let := strictResidueField k
      w (IsLocalRing.closedPoint F) ≠ x (IsLocalRing.closedPoint (strictResidueRing k))) :
    Spec (.of F) ⟶ strictChartSpecial rι pU :=
  IsOpenImmersion.lift sU w (by
    rintro _ ⟨z, rfl⟩
    have hm : w z ∈ (sU).opensRange := by
      rw [opensRange_puncturedSpecial,
        show z = IsLocalRing.closedPoint F from Subsingleton.elim _ _]
      exact mem_tameInfinityPuncturedOpen_of_ne k _ hw
    exact Scheme.Hom.mem_opensRange.1 hm)

/-- The lift to the punctured chart composes with the open immersion to the given point. -/
theorem tameInfinityPuncturedSpecialPoint_comp {F : Type u} [Field F]
    (w : Spec (.of F) ⟶ strictChartSpecial rι p)
    (hw : let := strictResidueField k
      w (IsLocalRing.closedPoint F) ≠ x (IsLocalRing.closedPoint (strictResidueRing k))) :
    tameInfinityPuncturedSpecialPoint k w hw ≫ sU = w :=
  IsOpenImmersion.lift_fac _ _ _

local notation "s∞" => strictChartSpecialMap rι v∞ (tameInfinityPuncturedToInfiniteChart_over k)
local notation "T∞" => strictChartMap rι v∞ (tameInfinityPuncturedToInfiniteChart_over k)
local notation "iq" => pullback.fst (strictChartStructure rι q) (strictTraitSpecialPoint k)

private theorem infiniteFourierSpecialToSource_eq :
    infiniteFourierSpecialToSource k = iq ≫ strictChartProjection rι q ≫ pullback.fst p∞ b∞ ≫
      ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom :=
  rfl

private theorem puncturedSpecialMap_comp_source :
    s∞ ≫ infiniteFourierSpecialToSource k =
      (iU ≫ strictChartProjection rι pU) ≫ tameInfinityPuncturedToGm k ≫ (gmOpen k).ι ≫ fₐ := by
  have hi : s∞ ≫ iq = iU ≫ T∞ := pullback.lift_fst _ _ _
  have hT : T∞ ≫ strictChartProjection rι q = strictChartProjection rι pU ≫ v∞ :=
    strictChartMap_projection rι v∞ (tameInfinityPuncturedToInfiniteChart_over k)
  have hs : v ≫ tameInfinityToInfiniteChart k ≫ pullback.fst p∞ b∞ ≫
      ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom =
        tameInfinityPuncturedToGm k ≫ (gmOpen k).ι ≫ fₐ := by
    simpa only [Category.assoc] using tameInfinityPuncturedToInfiniteChart_source k
  rw [infiniteFourierSpecialToSource_eq]
  simp only [Category.assoc, reassoc_of% hi, reassoc_of% hT, hs]

/-- Every point of the punctured special chart maps to the open of the Fourier chart lying
over the punctured affine source line. -/
theorem tameInfinityPuncturedSpecialMap_mem_lisseOpen (z : strictChartSpecial rι pU) :
    s∞ z ∈ infiniteFourierLisseSpecialOpen k (gmOpen k) := by
  change (infiniteFourierSpecialToSource k) (s∞ z) ∈ ((gmOpen k).ι ≫ fₐ).opensRange
  rw [← Scheme.Hom.comp_apply, puncturedSpecialMap_comp_source]
  exact ⟨(tameInfinityPuncturedToGm k) ((iU ≫ strictChartProjection rι pU) z), rfl⟩

end Langlands.Henniart.Laumon
