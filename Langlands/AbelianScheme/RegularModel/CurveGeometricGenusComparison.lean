import Langlands.AbelianScheme.CurveSmoothLocusNormalization
import Langlands.AbelianScheme.RegularModel.CurvePicardTorsionBoundStatement
import Langlands.AbelianScheme.SmoothLocusNormalizationIso
import WeilConjectures.Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-! # Comparisons for the geometric genus of a proper curve -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

namespace Langlands.AbelianScheme

private theorem field_locallyOfFinitePresentation_of_isProper {k : Type u} [Field k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p] : LocallyOfFinitePresentation p :=
  Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing p

/-- For a geometrically reduced proper scheme the geometric genus can be computed from
the normalization in the smooth locus of the algebraic-closure base change. -/
theorem curveGeometricGenus_eq_normalization_of_geometricallyReduced
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p]
    [GeometricallyReduced p] :
    let L := AlgebraicClosure k
    let t := Spec.algebraMap k L
    let q := pullback.snd p t
    letI : IsLocallyNoetherian (pullback p t) := LocallyOfFiniteType.isLocallyNoetherian q
    letI : LocallyOfFinitePresentation q := field_locallyOfFinitePresentation_of_isProper q
    letI : (smoothLocusNormalization q).Over (Spec (.of L)) :=
      ⟨fromSmoothLocusNormalization q ≫ q⟩
    curveGeometricGenus p = Scheme.arithmeticGenus L (smoothLocusNormalization q) := by
  let L := AlgebraicClosure k
  let t := Spec.algebraMap k L
  let YL := pullback p t
  let q := pullback.snd p t
  let i := YL.nilradical.subschemeι
  let r := i ≫ q
  haveI : IsProper q := inferInstanceAs (IsProper (pullback.snd p t))
  haveI : IsProper r := inferInstanceAs (IsProper (i ≫ q))
  haveI : IsLocallyNoetherian YL := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : IsLocallyNoetherian YL.nilradical.subscheme := LocallyOfFiniteType.isLocallyNoetherian r
  haveI : LocallyOfFinitePresentation q := field_locallyOfFinitePresentation_of_isProper q
  haveI : LocallyOfFinitePresentation r := field_locallyOfFinitePresentation_of_isProper r
  haveI : IsReduced YL := inferInstanceAs (IsReduced (pullback p t))
  haveI : IsIso i := (Scheme.isIso_subschemeι_iff_eq_bot _).mpr YL.nilradical_eq_bot
  haveI : IsNoetherian YL := isNoetherian_of_locallyOfFiniteType q
  haveI : IsNoetherian YL.nilradical.subscheme := isNoetherian_of_locallyOfFiniteType r
  let N := smoothLocusNormalization q
  let R := smoothLocusNormalization r
  letI NOver : N.Over (Spec (.of L)) := ⟨fromSmoothLocusNormalization q ≫ q⟩
  letI ROver : R.Over (Spec (.of L)) := ⟨fromSmoothLocusNormalization r ≫ r⟩
  obtain ⟨e, he⟩ := exists_smoothLocusNormalizationIso_of_iso_square
    r q (asIso i) (Iso.refl _) (by simp [r])
  have heOver : @Scheme.Hom.IsOver R N e.hom (Spec (.of L)) ROver NOver := by
    constructor
    change e.hom ≫ fromSmoothLocusNormalization q ≫ q = fromSmoothLocusNormalization r ≫ r
    simpa [r, Category.assoc] using congrArg (· ≫ q) he
  exact @arithmeticGenus_eq_of_iso_over_field L _ R N ROver NOver e heOver

/-- For a reduced proper scheme over an algebraically closed field, the geometric genus
is the first structure-sheaf cohomology dimension of its normalization in the smooth locus. -/
theorem curveGeometricGenus_eq_normalization_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    [IsProper p] [IsReduced Y] :
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
    letI : LocallyOfFinitePresentation p := field_locallyOfFinitePresentation_of_isProper p
    letI : (smoothLocusNormalization p).Over (Spec (.of k)) :=
      ⟨fromSmoothLocusNormalization p ≫ p⟩
    curveGeometricGenus p = Scheme.arithmeticGenus k (smoothLocusNormalization p) := by
  let L := AlgebraicClosure k
  let t := Spec.algebraMap k L
  let YL := pullback p t
  let q := pullback.snd p t
  let g := pullback.fst p t
  haveI : IsProper q := inferInstanceAs (IsProper (pullback.snd p t))
  haveI : IsIso (CommRingCat.ofHom (algebraMap k L)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr IsAlgClosed.algebraMap_bijective_of_isIntegral
  haveI : IsIso t := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k L))))
  haveI : IsIso g := (IsPullback.of_hasPullback p t).isIso_fst_of_isIso
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsLocallyNoetherian YL := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : LocallyOfFinitePresentation p := field_locallyOfFinitePresentation_of_isProper p
  haveI : LocallyOfFinitePresentation q := field_locallyOfFinitePresentation_of_isProper q
  haveI : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType p
  haveI : IsNoetherian YL := isNoetherian_of_locallyOfFiniteType q
  haveI : GeometricallyReduced p := GeometricallyReduced.of_perfectField p
  obtain ⟨e, he⟩ := exists_smoothLocusNormalizationIso_of_iso_square
    q p (asIso g) (asIso t) pullback.condition.symm
  let ν := fromSmoothLocusNormalization p
  let νL := fromSmoothLocusNormalization q
  haveI : IsFinite ν := isFinite_fromSmoothLocusNormalization_of_isProper p
  have he' : e.hom ≫ ν = νL ≫ g := he
  have h : IsPullback e.hom (νL ≫ q) (ν ≫ p) t := by
    apply IsPullback.of_horiz_isIso
    constructor
    simpa only [Category.assoc, q, g, pullback.condition] using congrArg (· ≫ p) he'
  exact (curveGeometricGenus_eq_normalization_of_geometricallyReduced p).trans
    (arithmeticGenus_eq_of_field_isPullback (ν ≫ p) (νL ≫ q) e.hom h)

end Langlands.AbelianScheme
