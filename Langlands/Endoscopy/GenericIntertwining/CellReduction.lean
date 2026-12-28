import Langlands.Endoscopy.GenericIntertwining.SplitCellCoefficient
import Langlands.Endoscopy.GenericIntertwining.UnitaryCellCoefficient
import Langlands.Endoscopy.GenericIntertwining.IteratedEquations
import Langlands.Endoscopy.GenericIntertwining.WallWord

/-! # Maximal steps from two continued rank-one Jacquet models -/

noncomputable section
open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Endoscopy.GenericIntertwining

open HarmonicAnalysis Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.NonabelianSystem

universe u g v
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The representative on the larger Levi acts on the copies of the
two smaller Levis by exactly the original conjugation. -/
def Refinement.innerLift {Q L N : Subgroup G} {P : OuterParabolic Q L N}
    (S T : Refinement P) (w : Lift S.ambientParabolic T.ambientParabolic) (hw : w.rep ∈ L)
    [LocallyCompactSpace L] : Lift S.innerParabolic T.innerParabolic :=
  ⟨⟨w.rep, hw⟩, fun g => w.carries g⟩

/-- The weak integral at the identity determines the full integral
formula for a morphism of the induced representations. -/
theorem Lift.realizes_of_one {D E : Parabolic G} (w : Lift D E)
    {π : Representation ℂ D.M V} [MeasurableSpace w.domain] {ξ : Measure w.domain}
    {J : (D.ind π).IntertwiningMap (E.ind (w.act π))}
    (h : ∀ f, HasWeylIntegral π D.N E.N w.rep ξ (D.eval π f) 1
      (E.eval (w.act π) (J f) 1)) : w.Realizes π ξ J := by
  intro f x
  obtain ⟨F, he, hi⟩ := h (D.ind π x f)
  refine ⟨F, ?_, ?_⟩
  · intro y
    rw [he, mul_one]
    rfl
  · rw [J.isIntertwining _ _ x f] at hi
    change HarmonicAnalysis.SmoothWeakIntegral.HasIntegral π ξ F
      (E.eval (w.act π) (J f) (1 * x)) at hi
    rwa [one_mul] at hi

namespace InversionField

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (A : Extension K)
    (e : ReciprocityFamily K) (ε : Assignment.{u,u} K) (hε : IsSystem K e ε)
    (ψ : AdditiveCharacter K A) (μ : SelfDualMeasure K A ψ)
    (ν : ∀ k : InversionField K A, SelfDualMeasure K k.val
      (traceCharacter K A k.val k.property ψ))
    [MeasurableSpace G] [BorelSpace G] {D E : Parabolic G}

/-- One common pair of models for the whole induced representation at
the given point. The two convergence regions on the line may differ. -/
inductive CellFiber (w : Lift D E) (H : Subgroup G) [m : MeasurableSpace w.domain]
    (ξ : Measure w.domain) (r : ShahidiStep (InversionField K A)) (t : ℂ) :
    (π : Representation ℂ D.M V) → Module.Dual ℂ (D.sections π) →
      Module.Dual ℂ (E.sections (w.act π)) → Prop where
  | line {I : Type} [Fintype I] (π₀ : Representation ℂ D.M V)
      (L : D.M →* Multiplicative (I → ℤ)) (q : ℝ) (b : ℂ → I → ℂ)
      (τ : ℂ → Representation ℂ D.M V)
      (hτ : τ = fun z => unramifiedTwist π₀ L q (b z))
      (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) Set.univ)
      (ht : D.toLevi.HasFlatExtensions H τ) (ht' : w.pullback.HasFlatExtensions H τ)
      (y : w.JacquetLine H τ) (z : ℂ) (hz : z ∈ y.S)
      (F : InversionField K A)
      (hc : SplitModels K A e ε ψ μ ν F r t y ξ z ∨
        ∃ (B : InversionField K A) (h : F.val.field ≤ B.val.field),
          UnitaryModels K A e ε ψ μ ν F B h r t y ξ z) :
      CellFiber w H ξ r t (τ z) (y.Ω z).val (y.Ωw z).val

variable {K A e ε ψ μ ν}

theorem CellFiber.coefficient (hε : IsSystem K e ε)
    {w : Lift D E} {H : Subgroup G} [MeasurableSpace w.domain]
    {ξ : Measure w.domain} {r : ShahidiStep (InversionField K A)} {t : ℂ}
    {π : Representation ℂ D.M V} {ω : Module.Dual ℂ (D.sections π)}
    {ω' : Module.Dual ℂ (E.sections (w.act π))}
    (hc : CellFiber K A e ε ψ μ ν w H ξ r t π ω ω') (hw : w.rep ∈ H)
    {J : (D.ind π).IntertwiningMap (E.ind (w.act π))} (hj : w.Realizes π ξ J) :
    ∀ f, r.coefficient (conjugate K A e ε hε ψ μ ν) t * ω' (J f) = ω f := by
  cases hc with
  | line π₀ L q b τ hτ hb ht ht' y z hz F hc =>
    have htgt := w.targetExtensions hw ht'
    rcases hc with h | ⟨B, h, h'⟩
    · exact split_models_coefficient K A e ε hε ψ μ ν F r t y hτ hb ht htgt hz hj h
    · exact unitary_models_coefficient K A e ε hε ψ μ ν F B h r t y hτ hb ht htgt hz hj h'

open Refinement
variable (K A e ε ψ μ ν) [SecondCountableTopology G] {U : Subgroup G}

/-- Decompose a represented segment by measured products. At each leaf
use the continued models inside the larger Levi and the projected measure. -/
inductive CellReduction (χ : U →* ℂˣ) (t : ℂ) :
    {D E : Parabolic G} → (w : Lift D E) → w.Segment χ V →
      List (ShahidiStep (InversionField K A)) → Prop where
  | inner {Q L N : Subgroup G} {P : OuterParabolic Q L N} (S T : Refinement P)
      (w : Lift S.ambientParabolic T.ambientParabolic) (hw : w.rep ∈ L)
      (π : Representation ℂ S.M V) (hs : IsSmooth π) (H : Subgroup L) [CompactSpace H]
      (hk : (⟨w.rep, hw⟩ : L) ∈ H) (hM : IsClosed (S.M : Set G))
      (hT : Jacquet.Localization.IsLimitOfCompactSubgroups T.N)
      [MeasurableSpace w.domain] [BorelSpace w.domain]
      [mi : MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L))]
      [BorelSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L))]
      (ξ : Measure w.domain)
      (J : (S.inside (SmoothRep.of π hs)).representation.IntertwiningMap
        (T.inside (SmoothRep.pullback w.levi.symm (SmoothRep.of π hs))).representation)
      (R : (S.ambientParabolic.ind π).IntertwiningMap
        (T.ambientParabolic.ind (w.act π)))
      (hJ : ∀ φ : S.inside (SmoothRep.of π hs),
        HasWeylIntegral (S.innerRep (SmoothRep.of π hs)) (S.N.subgroupOf L)
        (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L) (ξ.map (S.weylQuotientEquiv T ⟨w.rep, hw⟩))
        φ.1.1 1 ((J φ).1.1 1))
      (hR : w.Realizes π ξ R)
      (o : JacquetCell U) (ω : Module.Dual ℂ (S.inside (SmoothRep.of π hs)))
      (ω' : Module.Dual ℂ (T.inside (SmoothRep.pullback w.levi.symm (SmoothRep.of π hs))))
      (Ω : Whittaker.functionals U χ (S.ambientParabolic.ind π))
      (Ω' : Whittaker.functionals U χ (T.ambientParabolic.ind (w.act π)))
      (h : IsOuterJacquet (S := S) (A := SmoothRep.of π hs) o.long
        (χ.comp (Subgroup.inclusion o.le)) o.μ ω Ω.val)
      (h' : IsOuterJacquet (S := T) (A := SmoothRep.pullback w.levi.symm (SmoothRep.of π hs)) o.long
        (χ.comp (Subgroup.inclusion o.le)) o.μ ω' Ω'.val)
      (r : ShahidiStep (InversionField K A))
      (hc : letI := P.closedLevi.locallyCompactSpace
        CellFiber K A e ε ψ μ ν (S.innerLift T w hw) H (m := mi)
          (@Measure.map _ _ _ mi (S.weylQuotientEquiv T ⟨w.rep, hw⟩) ξ)
          r t (S.innerRep (SmoothRep.of π hs)) ω ω') :
      CellReduction χ t w ⟨π, R, Ω, Ω'⟩ [r]
  | mul {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
      (p : LiftProduct a b w) {X : w.Segment χ V} (q : p.Split X)
      (hM : IsClosed (D.M : Set G)) (c : WeylProductCoordinates a b)
      [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
      (α : Measure a.domain) (β : Measure b.domain) (ξ : Measure w.domain)
      [SFinite α] [SFinite β] (hc : MeasurePreserving (c.chart w) (α.prod β) ξ)
      (hX : X.Integral ξ) (ha : q.left.Integral α) (hb : q.right.Integral β)
      {l l' : List (ShahidiStep (InversionField K A))}
      (left : CellReduction χ t a q.left l) (right : CellReduction χ t b q.right l') :
      CellReduction χ t w X (l ++ l')

namespace CellReduction

variable {K A e ε ψ μ ν} {χ : U →* ℂˣ} {D E : Parabolic G} {w : Lift D E}
    {X : w.Segment χ V} {l : List (ShahidiStep (InversionField K A))}

/-- Compute all inner coefficients with the conjugate character, then compose
in the specified order, including the central corrections to the lifts. -/
theorem reduces (hε : IsSystem K e ε) {t : ℂ} (h : CellReduction K A e ε ψ μ ν χ t w X l) :
    X.Reduces (l.map fun r => r.coefficient (conjugate K A e ε hε ψ μ ν) t) := by
  induction h with
  | @inner Q L N P S T w hw π hs H _ hk hM hT _ _ mi _ ξ J R hJ hR o ω ω' Ω Ω' h h' r hc =>
    refine ⟨_, ⟨WeylReduction.inner S T w hw π hs H hk hM hT ξ J R hJ
      hR o ω ω' Ω Ω' h h' (r.coefficient (conjugate K A e ε hε ψ μ ν) t) ?_⟩⟩
    let : LocallyCompactSpace L := P.closedLevi.locallyCompactSpace
    let : MeasurableSpace (S.innerLift T w hw).domain := mi
    exact hc.coefficient hε hk ((S.innerLift T w hw).realizes_of_one (J := J) hJ)
  | mul p q hM c α β ξ hc hX ha hb left right ih ih' =>
    rw [List.map_append]
    exact q.reduces hM c hc hX ha hb ih ih'

end CellReduction
end InversionField

namespace PairAssembly.WeylWeights.WallWord
open Filter _root_.Topology ClassicalTits ClassicalWeight InversionProduct SignedPermutation ClassicalTable
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {D P : Parabolic G} {w : Lift D P} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {Q R : LeviParabolic D.M} {s : ℂ}

variable [SecondCountableTopology G] [MeasurableSpace G] {K : Subgroup G}
    {π : ℂ → Representation ℂ D.M V} {J : ∀ z, SameLeviFamily D.M (π z)}
    {u : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))}

/-- Identify the shifted wall coefficient from models of the individual
roots on an accumulating subset of the line. -/
theorem relation_of_cells [BorelSpace G] {x : PairAssembly.{u,u} F E m}
    {W : x.WeylWeights w d l k ι η} (b : W.WallWord Q R s)
    {S : Set ℂ} (hs : s ∈ S) (hc : IsPreconnected S)
    (hu : ∀ t ∈ S, Q.AnalyticTestAt K π u t) (hv : ∀ t ∈ S, R.AnalyticTestAt K π v t)
    (h : ∃ᶠ z in 𝓝[≠] s, ∃ a : W.WallChart Q R (π z) (u z) (v z),
      InversionField.CellReduction F E x.e x.ε x.ψ x.μ x.ν a.χ (b.slope * z)
        (a.c.shifted a.e) (a.shifted (J z)) b.steps) :
    Q.CoefficientRelation R K π (fun z => J z Q R) u v
      (W.scaledGamma Q R (W.edgeFields Q R)) S := by
  apply b.relation hs hc hu hv
  refine h.mono ?_
  rintro z ⟨a, ha⟩
  exact ⟨a, ha.reduces x.system⟩

end PairAssembly.WeylWeights.WallWord
end Langlands.Endoscopy.GenericIntertwining
