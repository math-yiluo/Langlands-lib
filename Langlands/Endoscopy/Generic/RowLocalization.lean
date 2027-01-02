import Langlands.Endoscopy.Generic.OrdinaryRows
import Langlands.Endoscopy.Generic.ChartLocalization

/-! # Localizing a transfer by separation of orbital classes -/

namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula Tempered BaseChange

universe g h i j k y r s

/-- Transfer to a test in a specified chart region. The target rows can be
finite combinations of ordinary rows, including a projected presentation. -/
def RowLocalizationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {θ : G →* G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    {I : Type i} {J : Type j} [Fintype J] {K : Type k}
    (D : TwistedTransferDatum.{g,i,r} G θ I) (N : I → G → Prop)
    (T : TwistedTransferDatum.{h,k,s} H (MonoidHom.id H) K) (C : K → H → Prop)
    (ν : Measure H) (z : I → J → K) (w : J → ℂ) (Z : I → Distribution H)
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] (e : OpenPartialHomeomorph Y H)
    (S : Set G) (V W : Set H) (f : SchwartzBruhat G),
    IsClassSystem θ N D.rep → IsClassSystem (MonoidHom.id H) C T.rep → T.IsNormalized ν →
    (∀ i b, Z i b = ∑ a, w a * ordinarySum T (z i a) b) →
    IsOpen V → V ⊆ e.target → IsClopen W → (∀ x ∈ W, ∃ k : H, k * x * k⁻¹ ∈ V) →
    (∀ i, (∀ a y, C (z i a) y → y ∈ W) ∨
      ((∀ a y, C (z i a) y → y ∉ W) ∧ ∀ x ∈ S, ¬ N i x)) →
    (∀ y ∈ Function.support f, ∃ x ∈ S, IsTwistedConjugate ⊤ θ x y) →
    (∃ h, D.Matches Z f h) → ∃ φ b, InChart e φ b ∧ Function.support b ⊆ V ∧ D.Matches Z f b

end Langlands.Endoscopy.Generic

