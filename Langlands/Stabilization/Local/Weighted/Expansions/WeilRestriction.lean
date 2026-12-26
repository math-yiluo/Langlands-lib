import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerRestriction

/-! # A common Haar factor from two exact sequences -/

noncomputable section
open MeasureTheory Topology

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Endoscopy.SimultaneousTransfer

/-- The product normalization on a single compact open subgroup. -/
def LevelVolume {G H D : Type} [Group H] [TopologicalSpace H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace D]
    (i : G → H) (q : H → D) (dg : Measure G) (dh : Measure H) (dD : Measure D) : Prop :=
  ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
    dh (K : Set H) = dg (i ⁻¹' (K : Set H)) * dD (q '' (K : Set H))

/-- Apply the exact-sequence normalization of III.2.4 to the ambient groups
and to two stabilizers, using the same Haar measure on the extra torus. -/
def WeilRestrictionStatement : Prop :=
  ∀ {G H D : Type} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup D]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace D]
    [BorelSpace G] [BorelSpace H] [BorelSpace D]
    [SecondCountableTopology G] [SecondCountableTopology H] [SecondCountableTopology D]
    [T2Space G] [T2Space H] [T2Space D]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [LocallyCompactSpace D]
    {dg : Measure G} {dh : Measure H} (dD : Measure D)
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] [dh.IsMulRightInvariant] [dD.IsHaarMeasure]
    {Z : Subgroup G} {T : Subgroup H} (i : G →* H) (q : H →* D)
    (m : OrbitMeasure dg Z) (n : OrbitMeasure dh T),
    IsClosedEmbedding i → Continuous q → q.ker = i.range →
    (pre : ∀ g, i g ∈ T ↔ g ∈ Z) → Function.Surjective (q.comp T.subtype) →
    LevelVolume i q dg dh dD →
    LevelVolume (fun z : Z => (⟨i z.val, (pre _).mpr z.property⟩ : T))
      (q.comp T.subtype) m.dh n.dh dD →
    ∃ C : CommonFactor i m n, MeasurePreserving (q ∘ C.a) C.ρ dD

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.WeilRestrictionStatement
