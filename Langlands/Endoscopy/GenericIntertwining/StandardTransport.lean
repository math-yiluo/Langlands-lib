import Langlands.Endoscopy.GenericIntertwining.QuotientHaar
import Langlands.Representation.Plancherel.StandardIntertwiningMeasure

/-! # Weyl transport of a common-Levi standard intertwining integral -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Lift

open MeasureTheory QuotientIntegration WeylProductCoordinates
open Aubert.General Plancherel Plancherel.StandardIntertwining
open HarmonicAnalysis.SmoothWeakIntegral
open scoped NNReal ENNReal

universe u v v'

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E : Parabolic G} (a : Lift D E) {P U : Subgroup G}
    (h : IsSemidirectDecomposition P E.M U) (hU : IsClosed (U : Set G))
    (hP : ∀ x : G, x ∈ D.P ↔ a.rep * x * a.rep⁻¹ ∈ P)
    (hN : ∀ x : G, x ∈ D.N ↔ a.rep * x * a.rep⁻¹ ∈ U)
    (δ : IsUnimodularModulus U hU) (δ' : IsUnimodularModulus E.N E.closed)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ D.M V} {A : SmoothRep.{0,u,v'} ℂ E.M}
    (e : (a.act π).Equiv A.representation)

/-- Conjugation into the parabolic used on the source side of the common-Levi integral. -/
def moveSource : Conjugator D ⟨P, E.M, U, h, hU⟩ where
  rep := a.rep
  carries := a.carries
  parabolic := hP
  radical := hN

/-- Left translation followed by the change of inducing carrier and the
identification of the two positive half-modulus conventions. -/
def standardSource : (D.ind π).IntertwiningMap
    ((DynamicNormalization.leviTwistedInductionFunctor h hU).obj A).representation :=
  (normalizedInductionLeviEquiv h hU δ A).toIntertwiningMap.comp
    (((Parabolic.mk P E.M U h hU).map e).comp
      ((a.moveSource h hU hP hN).left π).toIntertwiningMap)

@[simp] theorem standardSource_eval (f : D.sections π) (g : G) :
    Induction.eval P (leviInflatedInducingRepresentation h hU A)
      (a.standardSource h hU hP hN δ e f) g = e (D.eval π f (a.rep⁻¹ * g)) := rfl

variable (J : ((DynamicNormalization.leviTwistedInductionFunctor h hU).obj A).representation.IntertwiningMap
    ((DynamicNormalization.leviTwistedInductionFunctor E.split E.closed).obj A).representation)

/-- Return to the original inducing space after taking the standard integral. -/
def fromStandard : (D.ind π).IntertwiningMap (E.ind (a.act π)) :=
  (E.map e.symm).comp ((normalizedInductionLeviEquiv E.split E.closed δ' A).symm.toIntertwiningMap.comp
    (J.comp (a.standardSource h hU hP hN δ e)))

@[simp] theorem fromStandard_eval (f : D.sections π) (g : G) :
    E.eval (a.act π) (a.fromStandard h hU hP hN δ δ' e J f) g =
      e.symm (Induction.eval E.P (leviInflatedInducingRepresentation E.split E.closed A)
        (J (a.standardSource h hU hP hN δ e f)) g) := rfl

local instance quotientMeasurable (U U' : Subgroup G) :
    MeasurableSpace (QuotientSpace (U := U) U') := borel _

/-- Identification of the two quotient kernels by the membership test,
including the effect of a finite change of Haar scale. -/
theorem exists_realizes_fromStandard
    (ν : Measure (QuotientSpace (U := U) E.N))
    (hi : ∀ g : E.N, MeasurePreserving (rightTranslate (U.subgroupOf E.N) g) ν ν)
    (K : Subgroup G)
    (hm : ν (leftQuotientMap (U.subgroupOf E.N) '' {n : E.N | (n : G) ∈ K}) = 1)
    (hJ : ∀ f, StandardIntertwining.HasIntegral h hU E.N A ν f
      (Induction.eval E.P (leviInflatedInducingRepresentation E.split E.closed A) (J f)))
    (c : ℝ≥0) :
    ∃ μ : Measure a.domain,
      (∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) μ μ) ∧
      μ (patch a K) = c ∧
      a.Realizes π μ (((c : ℝ) : ℂ) • a.fromStandard h hU hP hN δ δ' e J) := by
  have hu : U = movedRadical D.N a.rep := by
    ext x
    change x ∈ U ↔ a.rep⁻¹ * x * (a.rep⁻¹)⁻¹ ∈ D.N
    rw [hN]
    simp [mul_assoc]
  subst U
  refine ⟨c • ν, fun g => (hi g).smul_measure c, ?_, ?_⟩
  · change (c : ℝ≥0∞) * ν _ = _
    change ν (patch a K) = 1 at hm
    rw [hm, mul_one]
  intro f g
  let f' := a.standardSource h hU hP hN δ e f
  have hv := ((hJ f' g).map e.symm.toIntertwiningMap).smul_measure_nnreal c
  refine ⟨_, ?_, (hasIntegral_comp_continuousMulEquiv_iff π a.levi.symm _ _ _).mp hv⟩
  intro y
  change e.symm (e (D.eval π f (a.rep⁻¹ * ((y : G) * g)))) = _
  rw [e.symm_apply_apply, mul_assoc]

end Langlands.Endoscopy.GenericIntertwining.Lift
