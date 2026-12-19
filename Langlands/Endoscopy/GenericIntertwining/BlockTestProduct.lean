import Langlands.Endoscopy.GenericIntertwining.AdjacentReduction
import Langlands.Endoscopy.GenericIntertwining.TestCoefficient

/-! # GL inversion products by compact tests at adjacent exchanges -/

noncomputable section

open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

open Refinement

section Segments

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {U : Subgroup G} {D E P : Parabolic G}
  {a : Lift D E} {b : Lift E P} {w : Lift D P}

variable {χ : U →* ℂˣ} {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The coefficient identity for one represented operator. -/
def Lift.Segment.Coefficient (X : w.Segment χ V) (C : ℂ) : Prop :=
  ∀ f, C * X.target.val (X.J f) = X.source.val f

theorem LiftProduct.Split.coefficient {p : LiftProduct a b w} {X : w.Segment χ V}
    (q : p.Split X) {C₁ C₂ : ℂ} (h₁ : q.left.Coefficient C₁) (h₂ : q.right.Coefficient C₂)
    (he : X.J = (P.map (p.align X.π)).comp (q.second.comp q.first)) :
    X.Coefficient (C₁ * C₂) := by
  intro f
  rw [he, mul_assoc]
  exact (congrArg (C₁ * ·) (h₂ (q.first f))).trans (h₁ f)

variable [SecondCountableTopology G] [MeasurableSpace G]

/-- Evidence at a single step, indexed by the actual operator and measure.
The inner coefficient is tested at one section with nonzero source value. -/
inductive Lift.TestStep (χ : U →* ℂˣ) : {D E : Parabolic G} → (w : Lift D E) →
    [m : MeasurableSpace w.domain] → @Measure w.domain m → w.Segment χ V → ℂ → Prop where
  | inner {Q L N : Subgroup G} {P : OuterParabolic Q L N} (S T : Refinement P)
      (w : Lift S.ambientParabolic T.ambientParabolic) (hw : w.rep ∈ L)
      (π : Representation ℂ S.M V) (hs : IsSmooth π) (K : Subgroup L) [CompactSpace K]
      (hk : (⟨w.rep, hw⟩ : L) ∈ K) (hM : IsClosed (S.M : Set G))
      (hT : Jacquet.Localization.IsLimitOfCompactSubgroups T.N)
      [m : MeasurableSpace w.domain] [BorelSpace w.domain]
      [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L))]
      [BorelSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L))]
      (μ : Measure w.domain)
      (J : (S.inside (SmoothRep.of π hs)).representation.IntertwiningMap
        (T.inside (SmoothRep.pullback w.levi.symm (SmoothRep.of π hs))).representation)
      (R : (S.ambientParabolic.ind π).IntertwiningMap
        (T.ambientParabolic.ind (w.act π)))
      (hJ : ∀ φ : S.inside (SmoothRep.of π hs),
        HasWeylIntegral (S.innerRep (SmoothRep.of π hs)) (S.N.subgroupOf L)
        (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L) (μ.map (S.weylQuotientEquiv T ⟨w.rep, hw⟩))
        φ.1.1 1 ((J φ).1.1 1))
      (hR : w.Realizes π μ R)
      (o : JacquetCell U) (ω : Module.Dual ℂ (S.inside (SmoothRep.of π hs)))
      (ω' : Module.Dual ℂ (T.inside (SmoothRep.pullback w.levi.symm (SmoothRep.of π hs))))
      (Ω : Whittaker.functionals U χ (S.ambientParabolic.ind π))
      (Ω' : Whittaker.functionals U χ (T.ambientParabolic.ind (w.act π)))
      [LocallyCompactSpace o.domain] (hx : o.IsOpenChart Q)
      (h : S.IsTestJacquet (SmoothRep.of π hs) o ω Ω.val)
      (h' : T.IsTestJacquet (SmoothRep.pullback w.levi.symm (SmoothRep.of π hs)) o ω' Ω'.val)
      (hd : Module.finrank ℂ (Whittaker.functionals U χ (S.ambientParabolic.ind π)) = 1)
      (C : ℂ) (φ : S.inside (SmoothRep.of π hs)) (hφ : ω φ ≠ 0) (hC : C * ω' (J φ) = ω φ) :
      Lift.TestStep χ w (m := m) μ ⟨π, R, Ω, Ω'⟩ C

variable [m : MeasurableSpace w.domain] {μ : Measure w.domain} {X : w.Segment χ V} {C : ℂ}

theorem Lift.TestStep.integral (h : Lift.TestStep χ w μ X C) : X.Integral μ := by
  cases h with
  | inner => exact ⟨by assumption, by assumption⟩

theorem Lift.TestStep.coefficient [BorelSpace G] (h : Lift.TestStep χ w μ X C) :
    X.Coefficient C := by
  cases h with
  | inner S T w hw π hs K hk hM hT μ J R hJ hR o ω ω' Ω Ω' hx h h' hd C φ hφ hC =>
    exact S.coefficient_of_test o T w hw π hs μ K hk hM hT J R hJ hR ω ω' Ω Ω' hx h h'
      hd C φ hφ hC

end Segments

namespace BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance blockTest_fieldTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance blockTest_fieldValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance blockTest_fieldLocal : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance blockTest_fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData
local instance blockTest_fieldT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance blockTest_glLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance blockTest_glNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ}

local instance blockTest_glSecondCountable (n : ℕ) :
    SecondCountableTopology (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearSecondCountableTopology n

variable [MeasurableSpace (GeneralLinear N F.Carrier)]
  {U : Subgroup (GeneralLinear N F.Carrier)} (χ : U →* ℂˣ)
  (V : Type v) [AddCommGroup V] [Module ℂ V]

variable [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)

/-- A length-additive factorization with actual intermediate operators
and functionals, terminating in adjacent exchanges on compact outer tests. -/
inductive TestProduct : (B : BlockShape N) → (w : Equiv.Perm (Fin B.length)) →
    (weyl F B w).Segment χ V → (Fin B.length × Fin B.length → ℂ) → Prop where
  | single {B : BlockShape N} {i j : Fin B.length} {X C} (hij : i.val + 1 = j.val)
      (h : Lift.TestStep χ (weyl F B (Equiv.swap i j)) (m := borel _)
        (weylMeasure F B (Equiv.swap i j) μ) X (C (i, j))) :
      TestProduct B (Equiv.swap i j) X C
  | mul {B : BlockShape N} {σ τ : Equiv.Perm (Fin B.length)} {X C}
      (hlen : permutationInversionCount B.length (τ * σ) =
        permutationInversionCount B.length τ + permutationInversionCount B.length σ)
      (q : (weylMul F B σ τ hlen).Split X)
      (hX : X.Integral (mw := borel _) (weylMeasure F B (τ * σ) μ))
      (first : TestProduct B σ q.left C)
      (second : TestProduct (permutedShape B σ) τ q.right (C ∘ permutationOnPairs σ.symm)) :
      TestProduct B (τ * σ) X C

variable {F χ V μ} {B : BlockShape N} {w : Equiv.Perm (Fin B.length)}
    {X : (weyl F B w).Segment χ V} {C : Fin B.length × Fin B.length → ℂ}

theorem TestProduct.integral (h : TestProduct F χ V μ B w X C) :
    X.Integral (mw := borel _) (weylMeasure F B w μ) := by
  cases h with
  | single _ h => exact Lift.TestStep.integral (m := borel _) h
  | mul _ _ h _ _ => exact h

variable [BorelSpace (GeneralLinear N F.Carrier)] [BorelSpace F.Carrier]
  [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The local coefficient for the full operator is the product over the
inversion set in the original labels, independent of the chosen splits. -/
theorem TestProduct.coefficient (h : TestProduct F χ V μ B w X C) :
    X.Coefficient (∏ a ∈ permutationInversions B.length w, C a) := by
  induction h with
  | single hij h =>
    rw [permutationInversions_adjacentSwap hij, Finset.prod_singleton]
    exact Lift.TestStep.coefficient (m := borel _) h
  | @mul B σ τ X C hlen q hX first second ih₁ ih₂ =>
    obtain ⟨hu, hd⟩ := permutationInversions_mul_of_length_additive τ σ hlen
    rw [hu, Finset.prod_union hd, Finset.prod_map]
    apply q.coefficient ih₁ ih₂
    have hc := weyl_comp F B σ τ hlen μ X.π hX.1
    exact (hc (J₁ := q.first) (J₂ := q.second) (J := X.J)
      first.integral.2 second.integral.2 hX.2).1

end BlockModels
end Langlands.Endoscopy.GenericIntertwining
