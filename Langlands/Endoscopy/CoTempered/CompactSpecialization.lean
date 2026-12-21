import Langlands.Endoscopy.CoTempered.MaximalValues
import Langlands.Endoscopy.UnitaryGerm

/-! # Specializing a compact family without prescribing its value at zero -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open MaximalReflection Filter _root_.Topology
universe g r

/-- Write the intertwining family in the two compact charts based at zero. -/
def Series.inChart {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G} (A B : Series.{g,r,0} ℂ K)
    (R : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act) (s : ℂ) :
    (A.induced 0).Sec →ₗ[ℂ] (B.induced 0).Sec :=
  (B.chart s 0).toLinearMap.comp ((R s).toLinearMap.comp (A.chart 0 s).toLinearMap)

/-- Equality of punctured families from an open comparison and existence of the
specialized intertwiner from an isometry test on the punctured family. -/
def CompactSpecializationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G} (A B : Series.{g,r,0} ℂ K)
    (R : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act),
    A.ClearedValues B R →
    (∀ (N : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act) (U : Set ℂ),
      A.ClearedValues B N → IsOpen U → U.Nonempty → (∀ s ∈ U, R s = N s) →
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), R s = N s) ∧
    ∀ (a : A.D.M → ℝ) (b : B.D.M → ℝ)
      (P : InnerProductSpace.Core ℂ (A.induced 0).Sec)
      (Q : InnerProductSpace.Core ℂ (B.induced 0).Sec),
      IsLine A.family a → IsLine B.family b →
      IsAdmissible (A.induced 0).act → IsAdmissible (B.induced 0).act →
      (∀ f, ∃ᶠ s in 𝓝[≠] (0 : ℂ),
        Q.inner (A.inChart B R s f) (A.inChart B R s f) = P.inner f f) →
      ∃ T : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act,
        (∀ s, s ≠ 0 → T s = R s) ∧ A.ClearedValues B T ∧ A.CompactValue B T ∧
          Charts.Holomorphic A.induced B.induced (A.chart 0) (B.chart 0) T

end Langlands.Endoscopy.CoTempered.MainDiagram
