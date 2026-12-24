import Langlands.Stabilization.Singular.TorusLift
import Langlands.Stabilization.Elliptic.GlobalObstruction

/-! # The projected obstruction in the strongly regular case -/

noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy.LocalDuality TorusTransporter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

/-- Normalization of the first evaluation for any torus by the global
Tate–Nakayama pairing, under the two coefficient comparisons. -/
def IsTorusEvaluation {F : Type} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (β : AdelicCentreH1 F T.toGrp → ComponentCharacters hT.isConnectedReductive_of_fieldSplitting) : Prop :=
  ∀ (y : TorusAdeleH1 F T) (z : fixedDual (centreAction hT.isConnectedReductive_of_fieldSplitting))
    (v : ℂˣ), β (toCentreH1 F T y) (component (centreAction hT.isConnectedReductive_of_fieldSplitting) z) = v ↔
      HasAdelicTorusValue F T y (fixedDualPullback (torusToFundamental F (AlgebraicClosure F) T hT) z) v

/-- The global torus pairing specifies a unique evaluation in semisimple
coordinates. For this normalization both obstruction predicates agree. -/
def TorusObstructionStatement : Prop :=
  (GlobalTorusTateNakayamaStatement →
    ∀ (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (hT : IsTorus T.toGrp), ∃! β, IsTorusEvaluation T hT β) ∧
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : RegularDatum F G) (hr : r.IsRegularElliptic) (hi : RepresentsPreimage r)
    (e : Components (relative r.a) ≃* Components (centreAction (hS r.a))),
    (datum r hr hi).IsComponentComparison (hI := hS r.a) e →
    ∀ R, IsLatticeComparison r.a R → ∀ W, IsGroupComparison r.a R W →
    ∀ E : AdelicEvaluations (hS r.a), IsTorusEvaluation r.a.scTorus r.a.scPreimage_isTorus E.beta →
    ∀ (a : AdelicClasses F G r.geometricClass) (χ : Elliptic.kottwitzGroup r.a →* ℂˣ),
      r.HasObstruction a χ ↔ ∀ γA : AdelicGroupPoints F G, ConjClasses.mk γA = a.val →
        (datum r hr hi).HasObstruction (hI := hS r.a) e E γA (χ.comp W.toMonoidHom)

end Langlands.Stabilization.Singular
