import Langlands.Endoscopy.CoTempered.CompactCharts
import Langlands.Endoscopy.CoTempered.RawContinuation

/-! # Recovering compact chart coefficients from point evaluations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology

universe g r t

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}

/-- An entire common denominator for values at compact arguments, with no
condition on the values at its zeros. -/
def Series.ClearedValues (Y Z : Series.{g,r,0} ℂ K)
    (T : ∀ s, (Y.induced s).act.IntertwiningMap (Z.induced s).act) : Prop :=
  ∃ d : ℂ → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ s, d s ≠ 0) ∧
    ∀ (f : (Y.induced 0).Sec) (k : K) (ω : Module.Dual ℂ Z.A),
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h Set.univ ∧
      ∀ s, d s ≠ 0 → d s * ω ((T s (Y.chart 0 s f)).1.1 k.val) = h s

/-- Finitely many point evaluations recover every compact-chart coefficient,
uniformly over the choice of intertwiner. Apply this to both composites
in the raw comparison, before removing the two normalizing factors. -/
def CompactCoefficientsStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G},
  (∀ {S : Type t} (Y Z : Series.{g,r,t} S K) (o : S) (f : (Y.induced o).Sec),
    ∃ (n : ℕ) (k : Fin n → K), ∀ l : Module.Dual ℂ (Z.induced o).Sec,
    ∃ ω : Fin n → Module.Dual ℂ Z.A, ∀ (s : S)
      (T : (Y.induced s).act.IntertwiningMap (Z.induced s).act),
      l (Z.chart s o (T (Y.chart o s f))) =
        ∑ i, ω i ((T (Y.chart o s f)).1.1 (k i).val)) ∧
  ∀ (D : CompactDiagram.{g,r} K) (B : ∀ s, (D.fiber s).Bottom),
    D.I.ClearedValues D.wI D.maximal → D.left.P₀.ClearedValues D.right.P₀ B →
    D.charts.RawRegular (fun s => ⟨D.maximal s, B s⟩)

end Langlands.Endoscopy.CoTempered.MainDiagram
