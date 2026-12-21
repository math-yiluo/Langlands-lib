import Langlands.GroupScheme.Loop.SpringerSpecialization
import Langlands.GroupScheme.Loop.SpringerCriterion
import Langlands.GroupScheme.Loop.ModelPoints
import Langlands.GroupScheme.IntegralModel.BaseChange
import Langlands.GroupScheme.IntegralModel.BaseChangeHom
import Langlands.GroupScheme.GaloisPointRational

/-! # The geometric affine Springer condition on the original integral model -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.FppfTorsor.TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting
universe u

section
variable {S T : Scheme.{u}} {G : GroupScheme S} {V : Over S} (α : SchemeAction G V)
  (x : 𝟙_ (Over S) ⟶ V)

/-- On a test scheme with a puncture, the translate of the reference section
by the indicated scheme point extends across the puncture. -/
def ExtendsTranslate {Y D : Over S} (i : Y ⟶ D) (g : Y.left ⟶ G.X.left) : Prop :=
  ∃ (h : Y ⟶ G.X) (y : D ⟶ V), h.left = g ∧ i ≫ y = α.act h (toUnit Y ≫ x)

/-- The Springer datum on a disc over an intermediate base obtained from
an action and a reference section on the original base. -/
def springerFromModel {K : Type u} [Field K] (a : T ⟶ S)
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ T) (U : V.left.Opens) :
    SpringerDatum (k := CommRingCat.of K) ((baseChange b).obj ((baseChange a).obj G)) :=
  letI := α
  SpringerDatum.specialize (k := CommRingCat.of K) (action a G V) b
    ((point a V (Over.mk b)).symm (toUnit _ ≫ x)) (pullback.fst V.hom a ⁻¹ᵁ U)

/-- The puncture in the category over the original base. -/
def modelPuncture {W : Scheme.{u}} (a : T ⟶ S) (j : W ⟶ T) : Over.mk (j ≫ a) ⟶ Over.mk a :=
  Over.homMk j

end

set_option maxHeartbeats 2400000 in
/-- The inverse translate extends on the geometric disc exactly when it
extends over the intermediate ring on the original model. Coefficient
automorphisms preserving this ring preserve and reflect the orbit condition. -/
def SpringerOrbitTransportStatement : Prop :=
  ∀ (R F A K : Type u) [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing A] [IsDomain A] [Field K] [Algebra R A] [Algebra A (LaurentSeries K)]
    [IsFractionRing A (LaurentSeries K)] [Algebra F (LaurentSeries K)] [Algebra R (LaurentSeries K)]
    [IsScalarTower R A (LaurentSeries K)] [IsScalarTower R F (LaurentSeries K)]
    (G : GroupScheme (Spec (CommRingCat.of F))) (N : IntegralModel R F G)
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of A)) [IsIso b]
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b = Spec.algebraMap A (LaurentSeries K))
    (V : Over (Spec (CommRingCat.of R))) (α : SchemeAction N.group V)
    (x : 𝟙_ _ ⟶ V) (U : V.left.Opens),
    let E := LaurentSeries K
    let B := (N.baseChange A E).baseChangeModel b hb
    let a := Spec.algebraMap R A
    let D := springerFromModel α x a b U
    let P := fun g => D.IntegralOrbit (A := CommAlgCat.of K K) (rationalLoopEquiv B g)
    let project := fun g => (baseChangeCoeffEquiv F E G g).left ≫ N.genericIso.inv.hom.hom.left ≫
      pullback.fst N.group.X.hom (Spec.algebraMap R F)
    (∀ g, P g ↔ ExtendsTranslate α x (modelPuncture a (Spec.algebraMap A E)) (project g⁻¹)) ∧
    ∀ (τ : E ≃ₐ[F] E),
      (∀ z, τ z ∈ Set.range (algebraMap A E) ↔ z ∈ Set.range (algebraMap A E)) →
      ∀ g, P (rationalConjugate F E G τ g) ↔ P g

end Langlands.Ngo.Counting
