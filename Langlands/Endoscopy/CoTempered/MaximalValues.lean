import Langlands.Endoscopy.CoTempered.CompactCoefficients
import Langlands.Endoscopy.CoTempered.WeylSeries
import Langlands.Endoscopy.CoTempered.MaximalReflection

/-! # Compact point evaluations of the normalized Weyl integral -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MaximalReflection MeasureTheory Filter _root_.Topology

universe g r

/-- A compact coefficient with a finite punctured limit takes that value at zero. -/
def Series.CompactValue {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G} (A B : Series.{g,r,0} ℂ K)
    (R : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act) : Prop :=
  ∀ (f : (A.induced 0).Sec) (k : K) (ω : Module.Dual ℂ B.A) (c : ℂ),
    let h := fun s => ω ((R s (A.chart 0 s f)).1.1 k.val)
    Tendsto h (𝓝[≠] 0) (𝓝 c) → h 0 = c

set_option maxHeartbeats 900000 in
/-- On an exponential line, compact evaluation suffices for continuation of
an operator given by the normalized Weyl integral on an open region. -/
def MaximalValuesStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,r,0} ℂ K)
    (w : Lift A.D A.D) [MeasurableSpace w.domain] (ν : Measure w.domain)
    (a : A.D.M → ℝ) (mult : ℂ → ℂ) (S U : Set ℂ)
    (R : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate w).induced s).act),
    IsLine A.family a → A.ClearedValues (A.translate w) R →
    IsOpen S → IsPreconnected S → 0 ∈ S → U ⊆ S → IsOpen U → U.Nonempty →
    (∀ s ∈ U, ∃ J : (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s))),
      w.Realizes (A.family s) ν J ∧ ∀ f, R s f = mult s • J f) →
    (Normalized K.toSubgroup w A.family ν (fun s => (mult s)⁻¹) R S U ↔
      A.CompactValue (A.translate w) R)

end Langlands.Endoscopy.CoTempered.MainDiagram
