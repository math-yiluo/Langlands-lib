import Langlands.Correspondence.Laumon.PuncturedKummerPowerCover
import WeilConjectures.WeilSheaf.CurveEndpoints
import WeilConjectures.WeilSheaf.CondensedModelBaseChange
import WeilConjectures.AlgebraicGeometry.AffineSpace.GeometricallyConnected
import WeilConjectures.AlgebraicGeometry.AffineSpace.LineSmooth

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "s" => Comma.hom (fourierPuncturedLine k)
local notation "π" => (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) :
  Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ Spec (CommRingCat.of k))

/-- The geometric fibre of the affine line over a field is irreducible. -/
theorem irreducibleSpace_affineLine_geometricFiber :
    IrreducibleSpace ↥(affineLine k ↘ Specₖ).geometricFiber := by
  let q := (affineLine k ↘ Specₖ).geometricFiberToAlgebraicClosure
  have h1 : SmoothOfRelativeDimension 1 (affineLine k ↘ Specₖ) :=
    affineLine.smoothOfRelativeDimension_one k
  have : SmoothOfRelativeDimension 1 q :=
    (inferInstance : SmoothOfRelativeDimension 1 (pullback.snd (affineLine k ↘ Specₖ) π))
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : IsRegular (affineLine k ↘ Specₖ).geometricFiber := IsRegular.of_smooth q
  have : ConnectedSpace ↥(affineLine k ↘ Specₖ).geometricFiber :=
    pullback_of_geometrically
      (GeometricallyConnected.geometrically_connectedSpace (f := affineLine k ↘ Specₖ)) _ _
  exact IsRegular.irreducibleSpace _

/-- The punctured line over a field has a point. -/
theorem nonempty_fourierPuncturedLine : Nonempty ↥(fourierPuncturedLine k).left :=
  by
  have : Nonempty ↥(fourierBase k).left := inferInstanceAs (Nonempty ↥(Spec (CommRingCat.of k)))
  exact ⟨(puncturedLineHomOfUnit k (X := fourierBase k) 1).left (Classical.arbitrary _)⟩

/-- The geometric fibre of the punctured line over a field has a point. -/
theorem nonempty_puncturedLine_geometricFiber : Nonempty ↥(s).geometricFiber := by
  have := nonempty_fourierPuncturedLine k
  let : (fourierPuncturedLine k).left.Over Specₖ := ⟨s⟩
  exact Scheme.Hom.nonempty_geometricFiber k (fourierPuncturedLine k).left

/-- The geometric fibre of the punctured line over a field is irreducible. -/
theorem irreducibleSpace_puncturedLine_geometricFiber :
    IrreducibleSpace ↥(s).geometricFiber := by
  have := irreducibleSpace_affineLine_geometricFiber k
  have := nonempty_puncturedLine_geometricFiber k
  let ι : (s).geometricFiber ⟶ (affineLine k ↘ Specₖ).geometricFiber :=
    Scheme.Hom.geometricFiberMap (puncturedLineInclusion k) rfl
  have : IsOpenImmersion ι :=
    Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @IsOpenImmersion) _ _
      (inferInstanceAs (IsOpenImmersion (puncturedLineInclusion k)))
  have hp : IsPreirreducible (Set.univ : Set ↥(s).geometricFiber) := by
    have h := (PreirreducibleSpace.isPreirreducible_univ
      (X := ↥(affineLine k ↘ Specₖ).geometricFiber)).preimage ι.isOpenEmbedding
    simpa using h
  exact { toPreirreducibleSpace := ⟨hp⟩, toNonempty := inferInstance }

/-- In the geometric fibre of the compactification of the punctured line, every point of the
geometric punctured line is a specialization of a point that specializes to a point outside
the geometric punctured line. -/
theorem puncturedLine_geometricFiber_specializes
    (y : ↥(s).geometricFiber) :
    ∃ y' : ↥(s).geometricFiber, y' ⤳ y ∧
      ∃ x : ↥((puncturedLineCompactification k).geometricFiber
          (t := 𝟙 Specₖ) (Category.comp_id s)).Z,
        x ∉ Set.range ((puncturedLineCompactification k).geometricFiber
          (t := 𝟙 Specₖ) (Category.comp_id s)).i ∧
        ((puncturedLineCompactification k).geometricFiber
          (t := 𝟙 Specₖ) (Category.comp_id s)).i y' ⤳ x := by
  let c := puncturedLineCompactification k
  let cb := c.geometricFiber (t := 𝟙 Specₖ) (Category.comp_id s)
  have := irreducibleSpace_puncturedLine_geometricFiber k
  have := nonempty_puncturedLine_geometricFiber k
  let g : cb.Z ⟶ Spec (CommRingCat.of (AlgebraicClosure k)) :=
    (c.g ≫ 𝟙 Specₖ).geometricFiberToAlgebraicClosure
  have hg : IsProper (c.g ≫ 𝟙 Specₖ) := inferInstance
  have : IsProper g := (inferInstance : IsProper (pullback.snd (c.g ≫ 𝟙 Specₖ) π))
  have h1 : SmoothOfRelativeDimension 1 (affineLine k ↘ Specₖ) :=
    affineLine.smoothOfRelativeDimension_one k
  have hs : SmoothOfRelativeDimension 1 s :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
      (puncturedLineInclusion k ≫ affineLine k ↘ Specₖ))
  have : SmoothOfRelativeDimension 1 (cb.i ≫ g) := by
    have h : cb.i ≫ g = (s).geometricFiberToAlgebraicClosure :=
      Scheme.Hom.geometricFiberMap_comp_geometricFiberToAlgebraicClosure c.i
        (c.i_comp_g_comp (t := 𝟙 Specₖ) (Category.comp_id s))
    rw [h]
    exact (inferInstance : SmoothOfRelativeDimension 1 (pullback.snd s π))
  have : IsAffine (s).geometricFiber :=
    have h0 : IsAffineHom s :=
      inferInstanceAs (IsAffineHom (puncturedLineInclusion k ≫ affineLine k ↘ Specₖ))
    have : IsAffineHom (s).geometricFiberToAlgebraicClosure :=
      (inferInstance : IsAffineHom (pullback.snd s π))
    isAffine_of_isAffineHom (s).geometricFiberToAlgebraicClosure
  have hi : ¬ IsClosed (Set.range cb.i) := not_isClosed_range_of_isProper cb.i g
  obtain ⟨y', hy', x, hx, hyx⟩ :=
    exists_specializes_notMem_range (𝟙 (s).geometricFiber) cb.i hi y
  exact ⟨y', hy', x, hx, hyx⟩

end Langlands.Henniart.Laumon
