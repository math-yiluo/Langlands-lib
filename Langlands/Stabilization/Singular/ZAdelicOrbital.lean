import Langlands.Stabilization.Singular.ZAdelicFibre

/-! # Weighted orbital sums on the geometric fibre of a z-extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.BaseChange
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open Global GroupScheme Geometric.Descent Elliptic
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
universe u

/-- On each matching pair the two quotient formulas have a common kernel measure. -/
def SameOrbitKernel {H G : Type u} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
    [IsTopologicalGroup H] [IsTopologicalGroup G] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace G] [BorelSpace G] {dh : Measure H} {dg : Measure G} {S : Set H} {T : Set G}
    (π : H →* G) (m : RegularOrbitalMeasures (MonoidHom.id _) dh S)
    (n : RegularOrbitalMeasures (MonoidHom.id _) dg T) : Prop :=
  ∀ (a : S) (b : T), π a.val = b.val →
    ∀ q : OpenProjection (twistedCentralizer (MonoidHom.id _) a.val)
      (twistedCentralizer (MonoidHom.id _) b.val), q.hom = π →
        q.SameKernel dh (m.centralizer a) dg (n.centralizer b)

/-- Comparison on individual classes and arbitrary weighted sums. Only the lower
centralizer measures need to be invariant under transport by conjugation. -/
def ZAdelicOrbitalStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (Z : CommGroupScheme (Spec (CommRingCat.of F)))
    (H G : GroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ H) (p : H ⟶ G)
    (h : IsZExtension i p),
    letI : IsAffineHom H.X.hom := h.source_reductive.isAffineHom
    letI : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    letI : IsAffineHom G.X.hom := h.target_reductive.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let π := (AdelicGroupPoints.map F H G p).toMonoidHom
    ∀ x : rationalPoints H, SemisimplePoint.IsSemisimple x →
      let y := rationalPoints.map p x
      IsConnectedReductive (fullCentralizer h.target_reductive y).group →
      let X := ConjClasses.mk (extendSection F H (AlgebraicClosure F) x)
      let Y := ConjClasses.mk (extendSection F G (AlgebraicClosure F) y)
      ∀ (dh : Measure (AdelicGroupPoints F H)) [dh.IsHaarMeasure]
        (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure]
        (m : RegularOrbitalMeasures (MonoidHom.id _) dh (adelicLocus F H X))
        (n : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G Y)),
        SameOrbitKernel π m n → CentralizerMeasuresConjugate n →
        ∃ e : AdelicClasses F H X ≃ AdelicClasses F G Y,
          (∀ c, (e c).val = ConjClasses.map π c.val) ∧
          ∀ (t : AdelicRepresentatives F H X) (s : AdelicRepresentatives F G Y)
            (f : AdelicGroupPoints F G → ℂ),
            let A := orbitalValue m (f ∘ π) ∘ adelicPoint F H X t
            let B := orbitalValue n f ∘ adelicPoint F G Y s
            (∀ c, A c = B (e c)) ∧
            ∀ w : AdelicClasses F G Y → ℂ,
              ((Function.support fun c => w (e c) * A c).Finite ↔
                (Function.support fun b => w b * B b).Finite) ∧
              (∑ᶠ c, w (e c) * A c) = ∑ᶠ b, w b * B b

end Langlands.Stabilization.Singular
