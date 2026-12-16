import Langlands.Ngo.Hitchin.Cameral
import Langlands.AlgebraicGeometry.CurveNormalization
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.NormalizationBirational.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne

/-! # Normalization of individual cameral and spectral covers

Ngô, §§4.4.3 and 4.8, pp. 60, 68–69. Normalize a reduced cover over a field,
including the cover obtained after pulling back to a splitting curve.
-/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] {Y : Scheme.{u}}

/-- The normalization of a reduced scheme of finite type over a field, as a
scheme over its target with the finite birational description. -/
def normalization (f : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsReduced Y] : {N : Over Y // IsCurveNormalization N.hom} := by
  letI : IsNoetherian Y :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian f
      __ := QuasiCompact.compactSpace_of_compactSpace f }
  let hY := finite_irreducibleComponents_of_isCompact Y
  let ξ := Y.stacksNormalization hY
  letI : IsFinite ξ := Scheme.isFinite_normalization
    (isNagataScheme_of_locallyOfFiniteType_over_field k f) hY
  letI : IsNoetherian (Y.normalizationScheme hY) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian ξ
      __ := QuasiCompact.compactSpace_of_compactSpace ξ }
  letI : Finite (irreducibleComponents Y) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  letI : Finite (irreducibleComponents (Y.normalizationScheme hY)) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  refine ⟨Over.mk ξ, ‹IsFinite ξ›, Y.isNormal_normalizationScheme hY, ?_⟩
  have hb : IsBirational ξ := Y.isBirational_normalization hY
  obtain ⟨U, hd, hi⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational ξ hb
    (Or.inl inferInstance) (Or.inl ⟨inferInstance, inferInstance⟩)
  refine ⟨U, hd, ?_, hi⟩
  refine (dense_iff_closure_eq.mpr (genericPoints.closure (α := Y.normalizationScheme hY))).mono ?_
  exact fun _ hz => scheme_genericPoints_mem_dense_open Y U.isOpen hd (hb.bijOn.mapsTo hz)

/-- The normalization of a finite reduced cover of a curve. -/
def normalizeCover (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (P : Over X.left) [IsFinite P.hom] [IsReduced P.left] :
    {N : Over P.left // IsCurveNormalization N.hom} :=
  normalization (P.hom ≫ X.hom)

/-- The normalization of a reduced cameral curve over a field-valued parameter. -/
def cameralNormalization {B : Scheme.{u}} (X : Over B) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (t : Spec (CommRingCat.of k) ⟶ B) {T C : Over X.left}
    (π : T ⟶ C) [IsFinite π.left] (a : Parameter X C (Over.mk t))
    [IsReduced (cameralCover X π a).left] :
    {N : Over (cameralCover X π a).left // IsCurveNormalization N.hom} :=
  normalization ((cameralCover X π a).hom ≫ pullback.fst t X.hom)

end Langlands.Ngo.Hitchin
