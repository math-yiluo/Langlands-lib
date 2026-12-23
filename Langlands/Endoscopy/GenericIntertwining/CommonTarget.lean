import Langlands.Endoscopy.GenericIntertwining.StandardTarget

/-! # Moving the intermediate parabolic while retaining its Levi -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.LiftProduct

open MeasureTheory QuotientIntegration WeylProductCoordinates
open Aubert.General Plancherel Plancherel.StandardIntertwining
open scoped NNReal ENNReal

universe u v v'

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E F : Parabolic G}
    {a : Lift D E} {b : Lift E F} {w : Lift D F} (p : LiftProduct a b w)
    {P U Q N : Subgroup G}
    (h : IsSemidirectDecomposition P E.M U) (hU : IsClosed (U : Set G))
    (h' : IsSemidirectDecomposition Q E.M N) (hN : IsClosed (N : Set G))
    (hP : ∀ x : G, x ∈ D.P ↔ a.rep * x * a.rep⁻¹ ∈ P)
    (hu : ∀ x : G, x ∈ D.N ↔ a.rep * x * a.rep⁻¹ ∈ U)
    (hQ : ∀ x : G, x ∈ Q ↔ b.rep * x * b.rep⁻¹ ∈ F.P)
    (hn : ∀ x : G, x ∈ N ↔ b.rep * x * b.rep⁻¹ ∈ F.N)

/-- A lift into another parabolic with the intermediate Levi. -/
def commonLift (a : Lift D E) : Lift D ⟨Q, E.M, N, h', hN⟩ := ⟨a.rep, a.carries⟩

/-- The last representative now transports the entire decomposition. -/
def returnConjugator (hQ : ∀ x : G, x ∈ Q ↔ b.rep * x * b.rep⁻¹ ∈ F.P)
    (hn : ∀ x : G, x ∈ N ↔ b.rep * x * b.rep⁻¹ ∈ F.N) :
    Conjugator ⟨Q, E.M, N, h', hN⟩ F := ⟨⟨b.rep, b.carries⟩, hQ, hn⟩

/-- Changing the intermediate parabolic preserves the discrepancy. -/
def returnProduct : LiftProduct (commonLift h' hN a) (returnConjugator h' hN hQ hn).toLift w :=
  ⟨p.z, p.central, p.rep⟩

variable (δ : IsUnimodularModulus U hU) (δ' : IsUnimodularModulus N hN)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ D.M V} {A : SmoothRep.{0,u,v'} ℂ E.M}
    (e : (a.act π).Equiv A.representation)
    (J : ((DynamicNormalization.leviTwistedInductionFunctor h hU).obj A).representation.IntertwiningMap
      ((DynamicNormalization.leviTwistedInductionFunctor h' hN).obj A).representation)
    (c : ℝ≥0)

/-- Induce in the common Levi, then use the target translation with the
original central correction. -/
def returnStandard : (D.ind π).IntertwiningMap (F.ind (w.act π)) :=
  (returnConjugator h' hN hQ hn).fromStandard (π := π) (A := A) (p.returnProduct h' hN hQ hn)
    h hU hP hu δ δ' e J c

attribute [local instance] Lift.quotientMeasurable

/-- The patch normalization and the integral formula both pass through
the change of intermediate parabolic. -/
theorem exists_realizes_returnStandard
    (ν : Measure (QuotientSpace (U := U) N))
    (hi : ∀ g : N, MeasurePreserving (rightTranslate (U.subgroupOf N) g) ν ν)
    (K : Subgroup G) (hb : b.rep ∈ K)
    (hm : ν (leftQuotientMap (U.subgroupOf N) '' {n : N | (n : G) ∈ K}) = 1)
    (hJ : ∀ f, StandardIntertwining.HasIntegral h hU N A ν f
      (Induction.eval Q (leviInflatedInducingRepresentation h' hN A) (J f))) :
    ∃ μ : Measure w.domain,
      (∀ g : F.N, MeasurePreserving (rightTranslate w.kernel g) μ μ) ∧
      μ (patch w K) = c ∧
      w.Realizes π μ (p.returnStandard h hU h' hN hP hu hQ hn δ δ' e J c) :=
  (returnConjugator h' hN hQ hn).exists_realizes_fromStandard (π := π) (A := A)
    (p.returnProduct h' hN hQ hn) h hU hP hu δ δ' e J c ν hi K hb hm hJ

end Langlands.Endoscopy.GenericIntertwining.LiftProduct
