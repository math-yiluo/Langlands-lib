import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizer
import Langlands.Stabilization.Elliptic.AdelicFibre
import Langlands.GroupScheme.ZExtension
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.TraceFormula.Local.UntwistedSpecialization
import Langlands.Analysis.Local.QuotientKernelCancellation

/-! # Adelic orbital quotients of a z-extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open Global GroupScheme Geometric.Descent Elliptic
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
universe u

/-- The inverse image of the neutral centralizer on the lower group gives
exactly the full centralizer of a semisimple lift. Haar measures with the
same kernel normalization give the same orbital measure. -/
def ZOrbitProjectionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (Z : CommGroupScheme (Spec (CommRingCat.of F)))
    (H G : GroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ H) (p : H ⟶ G)
    (h : IsZExtension i p),
    letI : IsAffineHom H.X.hom := h.source_reductive.isAffineHom
    letI : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    letI : IsAffineHom G.X.hom := h.target_reductive.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let π := (AdelicGroupPoints.map F H G p).toMonoidHom
    let j := affinePointsTarget Z.toGrp i (CommAlgCat.of F (Adeles F))
    Function.Surjective π ∧ Continuous π ∧ IsOpenMap π ∧
    π.ker = j.range ∧ π.ker ≤ Subgroup.center (AdelicGroupPoints F H) ∧
    (∀ C : Set (AdelicGroupPoints F G), IsCompact C →
      ∃ D : Set (AdelicGroupPoints F H), IsCompact D ∧ π '' D = C) ∧
    ∀ x : rationalPoints H, SemisimplePoint.IsSemisimple x →
      let y := rationalPoints.map p x
      let a := extendSection F H (Adeles F) x
      let b := extendSection F G (Adeles F) y
      let I := Subgroup.centralizer ({a} : Set (AdelicGroupPoints F H))
      let J : Subgroup (AdelicGroupPoints F G) :=
        (affinePointsTarget _ (neutralι h.target_reductive y) (CommAlgCat.of F (Adeles F))).range
      π a = b ∧ I = J.comap π ∧ IsClosed (J : Set (AdelicGroupPoints F G)) ∧
      ∃ (hJ : J ≤ Subgroup.centralizer ({b} : Set (AdelicGroupPoints F G)))
        (q : OpenProjection I J) (e : LeftQuotient I ≃ₜ LeftQuotient J),
        q.hom = π ∧ (∀ t, e (leftQuotientMap I t) = leftQuotientMap J (π t)) ∧
        ∀ [MeasurableSpace (AdelicGroupPoints F H)] [BorelSpace (AdelicGroupPoints F H)]
          [MeasurableSpace (AdelicGroupPoints F G)] [BorelSpace (AdelicGroupPoints F G)]
          [MeasurableSpace (LeftQuotient I)] [BorelSpace (LeftQuotient I)]
          [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
          (dh : Measure (AdelicGroupPoints F H)) [dh.IsHaarMeasure]
          (di : Measure I) [di.IsHaarMeasure] [di.IsMulRightInvariant]
          (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure]
          (dj : Measure J) [dj.IsHaarMeasure] [dj.IsMulRightInvariant]
          (νH : Measure (LeftQuotient I)) (ν : Measure (LeftQuotient J)),
          q.SameKernel dh di dg dj → IsCompatible I dh di νH → IsCompatible J dg dj ν →
          MeasurePreserving e νH ν ∧
          ∀ f : AdelicGroupPoints F G → ℂ,
            let Φ := Local.conjugationOrbit a (H := I) le_rfl (f ∘ π)
            let Ψ := Local.conjugationOrbit b (H := J) hJ f
            Φ = Ψ ∘ e ∧ (Integrable Φ νH ↔ Integrable Ψ ν) ∧
            (∫ t, Φ t ∂νH) = ∫ t, Ψ t ∂ν

end Langlands.Stabilization.Singular
