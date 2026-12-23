import Langlands.Endoscopy.GenericIntertwining.StandardTransport
import Langlands.Endoscopy.GenericIntertwining.TargetConjugation

/-! # Returning a standard integral to a conjugate target at fixed Haar scale -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Conjugator

open MeasureTheory QuotientIntegration WeylProductCoordinates
open Aubert.General Plancherel Plancherel.StandardIntertwining
open scoped NNReal ENNReal

universe u v v'

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E F : Parabolic G} {a : Lift D E} {w : Lift D F}
    (b : Conjugator E F) (p : LiftProduct a b.toLift w)

omit [LocallyCompactSpace G] in
/-- Conjugation by a representative at the chosen level preserves the
patch cut out by that level on the quotient. -/
theorem targetQuotient_preimage_patch (K : Subgroup G) (hb : b.rep ∈ K) :
    b.targetQuotient p ⁻¹' patch w K = patch a K := by
  let e := GroupTransport.subgroupEquiv (Continuous.innerConjugationEquiv b.rep) b.radical
  have he (y : E.N) : (e y : G) ∈ K ↔ (y : G) ∈ K := by
    change b.rep * y.val * b.rep⁻¹ ∈ K ↔ _
    refine ⟨fun h => ?_, fun h => K.mul_mem (K.mul_mem hb h) (K.inv_mem hb)⟩
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using
      K.mul_mem (K.mul_mem (K.inv_mem hb) h) hb
  ext q
  constructor
  · rintro ⟨y, hy, hq⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ⟨z, (he z).mp hy, (b.targetQuotient p).injective hq⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e z, (he z).mpr hz, rfl⟩

variable {P U : Subgroup G}
    (h : IsSemidirectDecomposition P E.M U) (hU : IsClosed (U : Set G))
    (hP : ∀ x : G, x ∈ D.P ↔ a.rep * x * a.rep⁻¹ ∈ P)
    (hN : ∀ x : G, x ∈ D.N ↔ a.rep * x * a.rep⁻¹ ∈ U)
    (δ : IsUnimodularModulus U hU) (δ' : IsUnimodularModulus E.N E.closed)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ D.M V} {A : SmoothRep.{0,u,v'} ℂ E.M}
    (e : (a.act π).Equiv A.representation)
    (J : ((DynamicNormalization.leviTwistedInductionFunctor h hU).obj A).representation.IntertwiningMap
      ((DynamicNormalization.leviTwistedInductionFunctor E.split E.closed).obj A).representation)
    (c : ℝ≥0)

/-- Scale a standard operator in a common Levi and translate the result
by the target conjugator with the prescribed central discrepancy. -/
def fromStandard : (D.ind π).IntertwiningMap (F.ind (w.act π)) :=
  (b.targetMap p π).comp (((c : ℝ) : ℂ) • a.fromStandard h hU hP hN δ δ' e J)

attribute [local instance] Lift.quotientMeasurable

/-- The rescaled operator uses a right invariant quotient measure whose
patch has mass `c` even after conjugating the target. -/
theorem exists_realizes_fromStandard
    (ν : Measure (QuotientSpace (U := U) E.N))
    (hi : ∀ g : E.N, MeasurePreserving (rightTranslate (U.subgroupOf E.N) g) ν ν)
    (K : Subgroup G) (hb : b.rep ∈ K)
    (hm : ν (leftQuotientMap (U.subgroupOf E.N) '' {n : E.N | (n : G) ∈ K}) = 1)
    (hJ : ∀ f, StandardIntertwining.HasIntegral h hU E.N A ν f
      (Induction.eval E.P (leviInflatedInducingRepresentation E.split E.closed A) (J f))) :
    ∃ μ : Measure w.domain,
      (∀ g : F.N, MeasurePreserving (rightTranslate w.kernel g) μ μ) ∧
      μ (patch w K) = c ∧
      w.Realizes π μ (b.fromStandard p h hU hP hN δ δ' e J c) := by
  let : MeasurableSpace a.domain := borel _
  let : BorelSpace a.domain := ⟨rfl⟩
  let : MeasurableSpace w.domain := borel _
  let : BorelSpace w.domain := ⟨rfl⟩
  obtain ⟨μ, hμ, hmass, hR⟩ := a.exists_realizes_fromStandard h hU hP hN δ δ' e J ν hi K hm hJ c
  refine ⟨μ.map (b.targetQuotient p), ?_, ?_, b.realizes_target p π hR⟩
  · exact ambientEquivQuotient_map_right_invariant (Continuous.innerConjugationEquiv b.rep)
      p.mem_moved b.radical μ hμ
  · have hq : MeasurableEmbedding (b.targetQuotient p) :=
      (b.targetQuotient p).toMeasurableEquiv.measurableEmbedding
    rw [hq.map_apply, b.targetQuotient_preimage_patch p K hb, hmass]

end Langlands.Endoscopy.GenericIntertwining.Conjugator
