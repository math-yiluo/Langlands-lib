import Langlands.Endoscopy.GenericIntertwining.RankOneRestriction
import Langlands.Endoscopy.GenericIntertwining.BlockTestProduct

/-! # A product of simple rank-one charts in the ambient intertwining integral -/

noncomputable section

open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.Endoscopy.GenericIntertwining.InversionField

open Refinement HarmonicAnalysis Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.NonabelianSystem

universe u g v

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (A : Extension K)
    (e : ReciprocityFamily K) (ε : Assignment.{u,u} K) (hε : IsSystem K e ε)
    (ψ : AdditiveCharacter K A) (μ : SelfDualMeasure K A ψ)
    (ν : ∀ k : InversionField K A, SelfDualMeasure K k.val
      (traceCharacter K A k.val k.property ψ))
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {U : Subgroup G}

/-- A decomposition into actual inner Weyl integrals in rank-one coordinates.
The spectral variable `t` is common to the word. -/
inductive ChartReduction (χ : U →* ℂˣ) (t : ℂ) :
    {D E : Parabolic G} → (w : Lift D E) → w.Segment χ V →
      List (ShahidiStep (InversionField K A)) → Prop where
  | inner {Q L N : Subgroup G} {P : OuterParabolic Q L N} (S T : Refinement P)
      (w : Lift S.ambientParabolic T.ambientParabolic) (hw : w.rep ∈ L)
      (π : Representation ℂ S.M V) (hs : IsSmooth π) (H : Subgroup L) [CompactSpace H]
      (hk : (⟨w.rep, hw⟩ : L) ∈ H) (hM : IsClosed (S.M : Set G))
      (hT : Jacquet.Localization.IsLimitOfCompactSubgroups T.N)
      [MeasurableSpace w.domain] [BorelSpace w.domain]
      [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L))]
      [BorelSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L))]
      (ξ : Measure w.domain)
      (J : (S.inside (SmoothRep.of π hs)).representation.IntertwiningMap
        (T.inside (SmoothRep.pullback w.levi.symm (SmoothRep.of π hs))).representation)
      (R : (S.ambientParabolic.ind π).IntertwiningMap
        (T.ambientParabolic.ind (w.act π)))
      (hJ : ∀ φ : S.inside (SmoothRep.of π hs), ∀ x,
        HasWeylIntegral (S.innerRep (SmoothRep.of π hs)) (S.N.subgroupOf L)
        (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L) (ξ.map (S.weylQuotientEquiv T ⟨w.rep, hw⟩))
        φ.1.1 x ((J φ).1.1 x))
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
      (hc : ∀ φ : S.inside (SmoothRep.of π hs), HasRankOneChart K A e ε ψ μ ν r t
        φ.1.1 (J φ).1.1 (ω φ) (ω' (J φ)) (S.innerRep (SmoothRep.of π hs))
        (S.N.subgroupOf L) (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L)
        (ξ.map (S.weylQuotientEquiv T ⟨w.rep, hw⟩))) :
      ChartReduction χ t w ⟨π, R, Ω, Ω'⟩ [r]
  | mul {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
      (p : LiftProduct a b w) {X : w.Segment χ V} (q : p.Split X)
      (hM : IsClosed (D.M : Set G)) (c : WeylProductCoordinates a b)
      [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
      (α : Measure a.domain) (β : Measure b.domain) (ξ : Measure w.domain)
      [SFinite α] [SFinite β] (hc : MeasurePreserving (c.chart w) (α.prod β) ξ)
      (hX : X.Integral ξ) (ha : q.left.Integral α) (hb : q.right.Integral β)
      {l l' : List (ShahidiStep (InversionField K A))}
      (left : ChartReduction χ t a q.left l) (right : ChartReduction χ t b q.right l') :
      ChartReduction χ t w X (l ++ l')

namespace ChartReduction

variable {K A e ε ψ μ ν} {χ : U →* ℂˣ} {D E : Parabolic G} {w : Lift D E}
    {X : w.Segment χ V} {l : List (ShahidiStep (InversionField K A))}

/-- Compute all inner coefficients with the conjugate character, then compose
in the specified order, including the central corrections to the lifts. -/
theorem reduces (hε : IsSystem K e ε) {t : ℂ} (h : ChartReduction K A e ε ψ μ ν χ t w X l) :
    X.Reduces (l.map fun r => r.coefficient (conjugate K A e ε hε ψ μ ν) t) := by
  induction h with
  | inner S T w hw π hs H hk hM hT ξ J R hJ hR o ω ω' Ω Ω' h h' r hc =>
    refine ⟨_, ⟨WeylReduction.inner S T w hw π hs H hk hM hT ξ J R (fun φ => hJ φ 1)
      hR o ω ω' Ω Ω' h h' (r.coefficient (conjugate K A e ε hε ψ μ ν) t) ?_⟩⟩
    intro φ
    exact restriction (V := V) (ρ := S.innerRep (SmoothRep.of π hs)) K A e ε hε ψ μ ν r t
      φ.1.1 (J φ).1.1 (hJ φ) (ω φ) (ω' (J φ)) (hc φ)
  | mul p q hM c α β ξ hc hX ha hb left right ih ih' =>
    rw [List.map_append]
    exact q.reduces hM c hc hX ha hb ih ih'

/-- The maximal coefficient on a segment, using its own grading and slope. -/
theorem coefficient (hε : IsSystem K e ε) (x : ArthurLine (InversionField K A))
    (hr : x.roots.Perm (l.flatMap fun r => r.line.roots))
    (i : List ℕ+) (hn : i.Nodup) (hi : ∀ b ∈ l.flatMap ShahidiStep.pieces, b.index ∈ i)
    (d z : ℂ) (h : ChartReduction K A e ε ψ μ ν χ (d * z) w X l) :
    X.Coefficient (x.shahidi (conjugate K A e ε hε ψ μ ν) (ShahidiStep.grouped l i) d z) := by
  intro f
  exact ShahidiStep.comparison _ l x hr i hn hi d z (a := w) (h.reduces hε) f

end ChartReduction

end Langlands.Endoscopy.GenericIntertwining.InversionField
