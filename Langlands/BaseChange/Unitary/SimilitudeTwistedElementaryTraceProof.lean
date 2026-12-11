import Langlands.BaseChange.Unitary.SimilitudeElementaryTrace
import Langlands.BaseChange.Unitary.SimilitudeLocalTopology
import Langlands.Representation.Jacquet.ElementaryTraceReduction
import Langlands.BaseChange.Unitary.SimilitudeRadicalModulus

/-!
# The twisted elementary trace for unramified unitary similitude groups

The twisted elementary trace of Labesse's Proposition 4 on the upper similitude group of an
unramified similitude datum, for its cyclic action: the core twisted trace
`Langlands.Jacquet.twistedDistribution_elementaryTest_of_level` at the standard radical and Levi
of the upper parameter, with the density identified with `rootDensity` by
`SimilitudeModel.elementaryTraceDensity_centralLevi`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Jacquet
open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

section Conclusion

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {D : UnramifiedSimilitudeDatum F n}
  (p : SimilitudeElementaryParameter D)
  {V : Type*} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The conclusion of the twisted similitude trace under its hypotheses. -/
theorem unramifiedSimilitudeTwistedElementaryTrace_conclusion
    (KL JL : CompactOpenLevel D.upper.G) (ρ : Representation ℂ D.upper.G V) (hρ : IsAdmissible ρ)
    (A : ρ.Equiv (ρ.comp D.action.toMonoidHom)) (hAl : A.toLinearMap ^ D.degree = 1)
    (hlev : IsElementaryTraceLevel KL JL (D.upper.standardRadical p.upper.shape) p.leviL
      (D.upper.standardOppositeRadical p.upper.shape) p.upper.t.val D.action)
    (hσNbar : ∀ g, D.action g ∈ D.upper.standardOppositeRadical p.upper.shape ↔
      g ∈ D.upper.standardOppositeRadical p.upper.shape)
    (hσJ : ∀ g, D.action g ∈ JL.subgroup ↔ g ∈ JL.subgroup)
    (hσ : Continuous D.action)
    (hσN : ∀ g, D.action g ∈ D.upper.standardRadical p.upper.shape ↔
      g ∈ D.upper.standardRadical p.upper.shape)
    (hσM : ∀ g, D.action g ∈ p.leviL ↔ g ∈ p.leviL)
    (hopen : IsOpen (elementarySupport KL p.leviL p.upper.t.val D.action)) :
    Module.Finite ℂ ↥(fixedVectors (action ρ (D.upper.standardRadical p.upper.shape) p.leviL
        (D.upper.standardLevi_le_normalizer p.upper.shape)) (KL.subgroup.comap p.leviL.subtype)) ∧
    elementaryTraceDensity (D.upper.standardRadical p.upper.shape) p.leviL
        (D.upper.isClosed_standardRadical p.upper.shape)
        (D.upper.standardLevi_le_normalizer p.upper.shape) p.upper.centralLevi.val =
      p.upper.rootDensity ∧
    twistedDistribution D.upper.normalizedHaar ρ hρ A.toLinearMap
        (twistedElementaryFunction p KL hσ hopen) =
      p.upper.rootDensity * LinearMap.trace ℂ _
        (twistedElementaryJacquetAction ρ (D.upper.standardRadical p.upper.shape) p.leviL
          (D.upper.standardLevi_le_normalizer p.upper.shape) JL.subgroup A hσN hσM hσJ
          p.upper.centralLevi) := by
  have core := twistedDistribution_elementaryTest_of_level D.upper.normalizedHaar ρ hρ
    KL JL (D.upper.standardRadical p.upper.shape) p.leviL
    (D.upper.standardOppositeRadical p.upper.shape)
    (D.upper.isClosed_standardRadical p.upper.shape) (D.upper.isClosed_standardLevi p.upper.shape)
    (D.upper.standardLevi_le_normalizer p.upper.shape) p.upper.centralLevi D.action A D.degree
    D.cyclic.pos hAl hlev hσJ hσNbar hσ hσN hσM hopen
  have hdens := D.upper.elementaryTraceDensity_centralLevi p.upper
  exact ⟨core.1, hdens, core.2.trans (congrArg (· * _) hdens)⟩

end Conclusion

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- **Twisted elementary trace for an unramified unitary similitude group**
[Labesse 1990, Prop. 4]. The binders are written out in the order of the statement's section
variables, so that the theorem's universe parameters correspond to the statement's. -/
theorem unramifiedSimilitudeTwistedElementaryTrace {F : Type*} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    {D : UnramifiedSimilitudeDatum F n} (p : SimilitudeElementaryParameter D)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (KL JL : CompactOpenLevel D.upper.G)
    (ρ : Representation ℂ D.upper.G V) (hρ : IsAdmissible ρ)
    (A : ρ.Equiv (ρ.comp D.action.toMonoidHom)) :
    UnramifiedSimilitudeTwistedElementaryTrace p KL JL ρ hρ A :=
  fun hAl hlev hσNbar hσJ hσ hσN hσM hopen =>
    unramifiedSimilitudeTwistedElementaryTrace_conclusion p KL JL ρ hρ A hAl hlev hσNbar hσJ hσ
      hσN hσM hopen

end Langlands.BaseChange.Unitary
