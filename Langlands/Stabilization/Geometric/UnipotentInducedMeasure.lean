import Langlands.Stabilization.Geometric.UnipotentRadicalSupport
import Langlands.Stabilization.Geometric.OrbitalMeasureExpansion
import Langlands.Stabilization.Geometric.Descent.IndexedLifts

/-! # A measure criterion for the rational unipotent induction matrix -/

noncomputable section

open Langlands.Global MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

attribute [local instance] GeometricTests.partTopology

namespace LeviInduction

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (I : LeviInduction A) {H : Type t} (Q : I.M.D.UnipotentLifts H) (y : H)

/-- The target component of a rational Levi lift. -/
abbrev targetIndex : A.G.Index := I.embedding.index (Q.rep y).i

/-- Conjugacy in the height domain, without translations by the central torus. -/
def targetClass (a : A.Z.domain A.V (A.G.indices A.V (I.targetIndex Q y))) : Set (A.G.Points A.V) :=
  {p | ∃ b : A.Z.domain A.V (A.G.indices A.V (I.targetIndex Q y)),
    IsConj a b ∧ (⟨A.G.indices A.V (I.targetIndex Q y), b.val⟩ : A.G.Points A.V) = p}

/-- A positive measure giving the measured Levi functional on constant terms.
Almost every class must meet the radical translate on an open set of parameters. -/
structure RadicalMeasure where
  measure : @Measure (A.Z.domain A.V (A.G.indices A.V (I.targetIndex Q y))) (borel _)
  finite : letI := borel (A.Z.domain A.V (A.G.indices A.V (I.targetIndex Q y)))
           SigmaFinite measure
  invariant : letI := borel (A.Z.domain A.V (A.G.indices A.V (I.targetIndex Q y)))
              ConjugacyInvariant measure
  cells : letI := borel (A.Z.domain A.V (A.G.indices A.V (I.targetIndex Q y)))
          ∀ᵐ a ∂measure, I.embedding.HasOpenRadicalIntersection A.V (Q.rep y).i
            ((Q.rep y).s⁻¹ * (Q.rep y).x) (I.targetClass Q y a)
  evaluates : letI := borel (A.Z.domain A.V (A.G.indices A.V (I.targetIndex Q y)))
              ∀ f g, I.constantTerm f g → OrbitalLift.value (Q.measure y) g =
                ∫ a, f.val ⟨A.G.indices A.V (I.targetIndex Q y), a⟩ ∂measure

end LeviInduction

/-- The coefficients of the positive measure give the constant-term row on
one component. With semisimple support they determine all unipotent coordinates,
and the global family of such rows determines the measured matrix. -/
def UnipotentInducedMeasureStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (I : LeviInduction A) {H : Type t} (Q : I.M.D.UnipotentLifts H)
    (hb : UnipotentBoundedStatement.{u})
    [∀ y, Fintype ↥(UnipotentIndices A.G A.V (I.targetIndex Q y))]
    (R : ∀ y, UnipotentIndices.Ratios A.D (I.targetIndex Q y) hb A.T.arch)
    (N : ∀ y, I.RadicalMeasure Q y),
    (∀ y, let j := A.G.indices A.V (I.targetIndex Q y)
          letI := borel (A.Z.domain A.V j)
          ∃ c : ↥(UnipotentIndices A.G A.V (I.targetIndex Q y)) → ℝ≥0,
          (∀ b, c b ≠ 0 ↔ (N y).measure {a | IsConj (((R y).lifts.rep b).heightPoint) a} ≠ 0) ∧
          (∀ f : A.T.space, Integrable (fun a => f.val ⟨j, a⟩) (N y).measure) ∧
          (∀ f g, I.constantTerm f g → OrbitalLift.value (Q.measure y) g =
            ∑ b, ((c b : ℝ) : ℂ) * OrbitalLift.value ((R y).measure b) f) ∧
          (I.SemisimpleSupport → ∀ e ∈ A.D.Γunip,
            (Q.ratio y : ℂ) * I.resΓ e (I.M.D.orbital (Q.rep y).orbitalClass) =
              ∑ b, ((c b : ℝ) : ℂ) * (R y).lifts.coord e b)) ∧
    (I.SemisimpleSupport →
      (∀ y e, e ∈ A.D.Γunip → I.resΓ e (I.M.D.orbital (Q.rep y).orbitalClass) ≠ 0 →
        ∃ c, A.D.orbital c = e ∧ I.embedding.HasOpenRadicalIntersection A.V
          (Q.rep y).i ((Q.rep y).s⁻¹ * (Q.rep y).x) c.val) ∧
      ∀ (K : ∀ i, Levels (A.G.component i).G), (∀ i, HyperspecialOutside A.V (K i)) →
      ∀ {B : Type t} [Fintype B] (P : A.D.UnipotentLifts B)
        (E : B ≃ ↥(A.G.rationalUnipotentLabels A.V)),
        (∀ x, (E x).val = (P.rep x).unipotentFactorClass) →
        ∀ b : H → B → ℂ, (∀ f g, I.constantTerm f g → ∀ y,
          (∑ x, b y x * OrbitalLift.value (P.measure x) f) =
            OrbitalLift.value (Q.measure y) g) ↔
          b = fun y x => (Q.ratio y : ℂ) *
            I.resΓ (A.D.orbital (P.rep x).orbitalClass) (I.M.D.orbital (Q.rep y).orbitalClass) /
              (P.ratio x : ℂ))

end Langlands.Stabilization.Geometric
