import Langlands.Endoscopy.GenericIntertwining.ComponentJacquet
import Langlands.Endoscopy.GenericIntertwining.ComponentWeyl
import Langlands.Endoscopy.GenericIntertwining.EntrySpecialization

/-! # Projecting a residual coefficient along a line of representations -/

noncomputable section
open MeasureTheory Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.Component

open Whittaker

universe g v t i

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] {D E : Parabolic G}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type t} [AddCommGroup W] [Module ℂ W]
    {ι : Type i} [Fintype ι] {K : Subgroup G}
    {π : ℂ → Representation ℂ D.M V} {w : Lift D E}

/-- Projections of a residual Jacquet line to an open subgroup. Only the
residual representative needs to be in the subgroup. The two cells use
their own regions of absolute convergence. -/
structure ProjectedLine (y : w.JacquetLine K π) (hN : D.N ≤ H) (hR : E.N ≤ H)
    (hw : w.rep ∈ H) (σ : ι → ℂ → Representation ℂ (part hN).M W) where
  subgroupOpen : IsOpen (H : Set G)
  unipotent : y.U ≤ H
  left : y.left.long ∈ H
  right : y.right.long ∈ H
  proj : ∀ i z, (leviPart hN (π z)).IntertwiningMap (σ i z)
  fixed : ∀ i z, (proj i z).toLinearMap = (proj i 0).toLinearMap
  sourceForm : ι → Module.Dual ℂ W
  targetForm : ι → Module.Dual ℂ W
  source_sum : y.ω = ∑ i, (sourceForm i).comp (proj i 0).toLinearMap
  target_sum : y.ωw = ∑ i, (targetForm i).comp (proj i 0).toLinearMap
  Ω : ∀ i z, functionals (y.U.subgroupOf H) (partChar unipotent y.ρ) ((part hN).ind (σ i z))
  Λ : ∀ i z, functionals (y.U.subgroupOf H) (partChar unipotent y.ρ)
    ((part hR).ind ((partLift hN hR w hw).act (σ i z)))
  source : ∀ i, (partCell unipotent y.left left).Continues (partChar unipotent y.ρ)
    (part hN) (K.subgroupOf H) (σ i) (sourceForm i) (Ω i) y.S y.B
  target : ∀ i, (partCell unipotent y.right right).Continues (partChar unipotent y.ρ)
    (part hR) (K.subgroupOf H) (fun z => (partLift hN hR w hw).act (σ i z))
    (targetForm i) (Λ i) y.S y.B'

namespace ProjectedLine

variable {y : w.JacquetLine K π} {hN : D.N ≤ H} {hR : E.N ≤ H} {hw : w.rep ∈ H}
    {σ : ι → ℂ → Representation ℂ (part hN).M W}
    (X : ProjectedLine y hN hR hw σ)

theorem source_eval (h : D.toLevi.HasFlatExtensions K π) {z : ℂ} (hz : z ∈ y.S)
    (f : D.sections (π z)) :
    (y.Ω z).val f = ∑ i, (X.Ω i z).val (project hN X.subgroupOpen (X.proj i z) f) := by
  obtain ⟨F, hF, rfl⟩ := h z f
  exact project_continues X.unipotent y.left X.left y.ρ hN X.subgroupOpen X.proj X.fixed
    X.source_sum y.source X.source (f := F) (fun s k hk => hF s 0 k hk) hz

theorem target_eval (h : E.toLevi.HasFlatExtensions K (fun z => w.act (π z)))
    {z : ℂ} (hz : z ∈ y.S) (f : E.sections (w.act (π z))) :
    (y.Ωw z).val f = ∑ i, (X.Λ i z).val
      (project hR X.subgroupOpen (moved hN hR w hw (X.proj i z)) f) := by
  obtain ⟨F, hF, rfl⟩ := h z f
  exact project_continues X.unipotent y.right X.right y.ρ hR X.subgroupOpen
    (fun i s => moved hN hR w hw (X.proj i s)) X.fixed X.target_sum y.target X.target
    (f := F) (fun s k hk => hF s 0 k hk) hz

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (partLift hN hR w hw).domain] [BorelSpace (partLift hN hR w hw).domain]
    {μ : Measure w.domain} {ν : Measure (partLift hN hR w hw).domain}

/-- Transfer one coefficient at any common point of Weyl convergence.
The Jacquet integrals can already be outside their regions of convergence. -/
theorem coefficient (hd : D.toLevi.HasFlatExtensions K π)
    (he : E.toLevi.HasFlatExtensions K (fun z => w.act (π z)))
    (hm : MeasurePreserving (partQuotient hN hR w hw) μ ν)
    (hM : IsClosed (D.M : Set G)) {z : ℂ} (hz : z ∈ y.S) (hs : ∀ i, IsSmooth (σ i z))
    {J : (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}
    {J' : ∀ i, ((part hN).ind (σ i z)).IntertwiningMap
      ((part hR).ind ((partLift hN hR w hw).act (σ i z)))}
    (hJ : w.Realizes (π z) μ J) (hJ' : ∀ i, (partLift hN hR w hw).Realizes (σ i z) ν (J' i))
    {C : ℂ} (hc : ∀ i f, C * (X.Λ i z).val (J' i f) = (X.Ω i z).val f)
    (f : D.sections (π z)) : C * (y.Ωw z).val (J f) = (y.Ω z).val f :=
  coefficient_sum hN hR w hw X.subgroupOpen hm hM hJ (fun i => X.proj i z) hs hJ'
    (Ω' := fun i => (X.Ω i z).val) (Λ' := fun i => (X.Λ i z).val)
    (X.source_eval hd hz) (X.target_eval he hz) hc f

/-- At this parameter each constituent has a convergent standard integral
and the same scalar in its local coefficient identity. -/
def OnSubgroup (X : ProjectedLine y hN hR hw σ)
    (ν : Measure (partLift hN hR w hw).domain) (z C : ℂ) : Prop :=
  ∀ i, IsSmooth (σ i z) ∧
    ∃ J' : ((part hN).ind (σ i z)).IntertwiningMap
        ((part hR).ind ((partLift hN hR w hw).act (σ i z))),
      (partLift hN hR w hw).Realizes (σ i z) ν J' ∧
      ∀ f, C * (X.Λ i z).val (J' f) = (X.Ω i z).val f

theorem frequent (hd : D.toLevi.HasFlatExtensions K π)
    (he : E.toLevi.HasFlatExtensions K (fun z => w.act (π z)))
    (hm : MeasurePreserving (partQuotient hN hR w hw) μ ν)
    (hM : IsClosed (D.M : Set G))
    {J : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}
    {c : ℂ → ℂ} {s : ℂ}
    (h : ∃ᶠ z in 𝓝[≠] s, z ∈ y.S ∧ w.Realizes (π z) μ (J z) ∧ X.OnSubgroup ν z (c z)) :
    ∃ᶠ z in 𝓝[≠] s, ∀ f : D.sections (π z), c z * (y.Ωw z).val (J z f) = (y.Ω z).val f := by
  refine h.mono ?_
  rintro z ⟨hz, hJ, hc⟩
  choose T ht hC using fun i => (hc i).2
  exact X.coefficient hd he hm hM hz (fun i => (hc i).1) hJ ht hC

section Exceptional

variable {P : Parabolic G} {ε : Conjugator P D} {u₀ : Lift P P}
    {τ : ℂ → Representation ℂ P.M V} {hP : P.N ≤ H} {hu : (ε.residual u₀).rep ∈ H}
    [MeasurableSpace (ε.residual u₀).domain] [BorelSpace (ε.residual u₀).domain]
    [MeasurableSpace (partLift hN hP (ε.residual u₀) hu).domain]
    [BorelSpace (partLift hN hP (ε.residual u₀) hu).domain]
    {S : Set (LeviParabolic P.M)} {L : ∀ z, SameLeviFamily P.M (τ z)}
    {r : ℂ → LeviParabolic P.M → LeviParabolic P.M → ℂ}
    {R : SameLeviFamily P.M (τ 0)} {κ c a : ℂ → ℂ} {s : ℂ}

/-- The exceptional equation on the ambient group from constituent
coefficients on an accumulating set. Neither the original Weyl lift nor
the source translation is required to belong to the open subgroup. -/
theorem exceptional
    {b : (ε.residual u₀).JacquetLine K (fun z => ε.toLift.act (τ z))}
    (Y : ProjectedLine b hN hP hu σ)
    (hε : ε.rep ∈ K) (hi : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val)
    (hk : (ε.residual u₀).rep ∈ K) (h₁ : P.toLevi ∈ S) (h₂ : u₀.pullback ∈ S)
    {J : ∀ z, (D.ind (ε.toLift.act (τ z))).IntertwiningMap
      (P.ind ((ε.residual u₀).act (ε.toLift.act (τ z))))}
    (hL : u₀.EntryGerm τ L (fun z => ε.translate u₀ (τ z) (J z)))
    (hs : s ∈ b.S) (hc : MeromorphicOn c b.S)
    (hd : D.toLevi.HasFlatExtensions K (fun z => ε.toLift.act (τ z)))
    (he : P.toLevi.HasFlatExtensions K (fun z => (ε.residual u₀).act (ε.toLift.act (τ z))))
    {m : Measure (ε.residual u₀).domain}
    {n : Measure (partLift hN hP (ε.residual u₀) hu).domain}
    (hm : MeasurePreserving (partQuotient hN hP (ε.residual u₀) hu) m n)
    (hM : IsClosed (D.M : Set G))
    (h : ∃ᶠ z in 𝓝[≠] s, z ∈ b.S ∧ (ε.residual u₀).Realizes (ε.toLift.act (τ z)) m (J z) ∧
      Y.OnSubgroup n z (c z))
    (ht : ∀ f : ∀ z, D.sections (ε.toLift.act (τ z)),
      Flat D K (fun z => ε.toLift.act (τ z)) f →
      MeromorphicOn (fun z => (b.Ωw z).val (J z (f z))) b.S)
    (hp : Tendsto (c * a) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hR : SameLeviFamily.IsNormalizedValue K S τ L r 0 R)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * (κ z * (r z P.toLevi u₀.pullback)⁻¹) = 1) :
    u₀.ExceptionalEquation ε (τ 0) (u₀.normalizedOperator (τ 0) R (κ 0))
      (b.Ω 0) (ε.target u₀ (τ 0) (b.Ωw 0)) :=
  ε.exceptional_of_entry u₀ hε hi b hk h₁ h₂ hL hs hc
    (Y.frequent hd he hm hM h) ht hp hR hκ hr

end Exceptional
end ProjectedLine
end Langlands.Endoscopy.GenericIntertwining.Component
