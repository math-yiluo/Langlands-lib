import Langlands.Analysis.Local.PeriodicQuotientAutomorphism
import Langlands.BaseChange.TwistedCharacter.BruhatSupport
import Langlands.BaseChange.TwistedCharacter.ParabolicOrbitSigmaGeometry
import Langlands.BaseChange.TwistedPseudoCoefficientInterpolation
import Langlands.Representation.Geometric.ParabolicOrbitIntegralComparison

/-! Periodic entrywise action preserves the supplied parabolic orbit measure. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.BaseChange

open GeneralLinear Geometric QuotientIntegration TwistedLocalDescent MeasureTheory

universe u v

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} [Algebra F E.Carrier]
  (T : E.TopologicalData) {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))

/-- The inverse action on the actual orbit quotient preserves the supplied measure. -/
def ParabolicOrbitSigmaMeasurePreserving :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [IsModuleTopology F E.Carrier], (E.Carrier ≃ₐ[F] E.Carrier) →
      ParabolicOrbitIntegralMeasures E.Carrier B C w → Prop := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ σ m
  let : MeasurableSpace (LeftQuotient (parabolicOrbitNestedIntersection E.Carrier B C w)) :=
    borel _
  let e := quotientAutomorphism _ (parabolicOrbitNestedKernelAut σ B C w)
    (parabolicOrbitNestedIntersectionStable σ B C w (entrywiseAut_permutation σ w))
  exact MeasurePreserving e.symm m.quotient m.quotient

/-- The kernel action is periodic by its inclusion into `GL_n`. Its inverse
quotient action therefore preserves every supplied compatible orbit measure. -/
theorem parabolicOrbitSigmaMeasurePreserving :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [IsModuleTopology F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
      (m : ParabolicOrbitIntegralMeasures E.Carrier B C w) {d : ℕ},
      d ≠ 0 → σ ^ d = 1 → ParabolicOrbitSigmaMeasurePreserving T B C w σ m := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  intro _ σ m d hd hσ
  let N := (parabolicOrbitStagesRetraction E.Carrier B C w).ker
  let I := parabolicOrbitNestedIntersection E.Carrier B C w
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : MeasurableSpace I := borel I
  let : BorelSpace I := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient I) := borel (LeftQuotient I)
  let : BorelSpace (LeftQuotient I) := ⟨rfl⟩
  let := T.unipotentRadicalLocallyCompactSpace C
  let : LocallyCompactSpace N :=
    (parabolicOrbitNestedRadicalEquiv E.Carrier B C w).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let := m.kernelHaar
  let := m.kernelRegular
  let := m.intersectionHaar
  let := m.intersectionRegular
  let := m.intersectionRight
  let α := parabolicOrbitNestedKernelAut σ B C w
  let incl (x : N) : GeneralLinear n E.Carrier := x.val.val.val
  have hα : Function.Semiconj incl (⇑α) (⇑(entrywiseAut σ n)) := fun _ => rfl
  have hperiod (x : N) : (⇑α)^[d] x = x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change incl ((⇑α)^[d] x) = incl x
    rw [hα.iterate_right d x, entrywiseAut_iterate_eq_pow, hσ, entrywiseAut_one_apply]
  exact (periodicQuotientAutomorphismPreservation I
    (isClosed_parabolicOrbitNestedIntersection E.Carrier B C w) m.compatible α
    (parabolicOrbitNestedIntersectionStable σ B C w (entrywiseAut_permutation σ w))
    hd hperiod).2

end Langlands.BaseChange
