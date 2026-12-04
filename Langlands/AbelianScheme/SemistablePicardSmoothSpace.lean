import Langlands.AbelianScheme.SemistableCurveFieldFibres
import Langlands.AlgebraicGeometry.NoetherianValuativeCriterion
import Langlands.AlgebraicGeometry.Picard.AffineBasePicardSheafAlgebraicSpaceProof
import Langlands.AlgebraicGeometry.Picard.CurvePicardSmoothAtlasProof

/-! # The smooth Picard algebraic space of a semistable curve over a DVR -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard

/-- The Picard functor of a semistable curve over a discrete valuation ring has representable
diagonal and a smooth étale surjective atlas. -/
theorem semistablePicardSmoothSpace {V : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] {X : Scheme.{u}} {f : X ⟶ Spec (.of V)}
    (hf : IsSemistableCurve f) :
    HasRepresentableDiagonal (picardFunctor f).obj ∧
      ∃ (U : Over (Spec (.of V))) (a : (schemeYoneda _).obj U ⟶ (picardFunctor f).obj),
        IsEtale a ∧ IsSurjective a ∧ Smooth U.hom := by
  have : IsProper f := hf.1
  have : Flat f := hf.2.1
  have : LocallyOfFinitePresentation f :=
    NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing f
  obtain ⟨hred, hconn⟩ := semistableCurve_geometricallyReducedConnected hf
  let := hred
  let := hconn
  refine ⟨(affineBasePicardSheafAlgebraicSpace V X f hf.1 hf.2.1 inferInstance hred hconn).1.1,
    curvePicardSmoothAtlas _ X f inferInstance hf.1 ?_
      (hasLocallyFiniteTypeSmoothSchemeAtlas_of_affineBase f)
      (hasSmoothRelativeAutomorphismSchemes_of_geometricallyReducedConnected f)⟩
  intro K _ t
  rw [(pullbackSymmetry t f).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact le_of_eq (semistableCurve_fieldFibres hf K t).2.2

end Langlands.AbelianScheme
