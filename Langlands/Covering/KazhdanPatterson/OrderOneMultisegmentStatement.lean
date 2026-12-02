import Langlands.Covering.KazhdanPatterson.OrderOneSegmentStatement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProduct
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum

/-! # The linear multisegment parametrizations in degree one -/

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Classification (HasScalarCharacter IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

/-- In degree one, the ordinary segment starting at the transport of each
first factor gives the same order condition and the same two representations
of the multisegment, as constituent relations after projection transport. -/
def OrderOneMultisegmentComparison
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hn : ((1 : ℕ) : F) ≠ 0) (hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity 1 F))
    (H : Fˣ →* Fˣ →* rootsOfUnity 1 F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
    {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : Prop :=
  let F₀ := AllFieldBZ.LocalFieldPackage.ofField F
  let T : F₀.TopologicalData := LocalFieldData.ofInstances F
  letI : TopologicalSpace F₀.Carrier := T.topology
  let G := fun s : ℕ => (K s).pointwiseMul (determinantTwist H c)
  let rank := fun i : Fin d.length => (d.segments i).val.rank
  ∃ A : ∀ i : Fin d.length, SupercuspidalRep.{u, u} (F := F₀.Carrier) (n := rank i),
    (∀ i : Fin d.length, Nonempty ((A i).obj ≅
      (orderOneToLinear (G (rank i)) (D (rank i)) ε).obj ((d.segments i).val.member 0))) ∧
    let segments : Fin d.length → T.Segment.{u, u} := fun i =>
      { base := ⟨rank i, (d.segments i).val.rank_pos, (A i).isoClass⟩
        length := (d.segments i).val.length
        length_pos := (d.segments i).val.length_pos }
    let BlockFamily :=
      ∀ i : Fin d.length, SmoothRep.{0, u, u} ℂ (GeneralLinear (segments i).degree F₀.Carrier)
    let datum (blocks : BlockFamily) : T.SegmentProductDatum.{u, u} r :=
      ⟨d.length, segments, d.degree_sum, blocks⟩
    (d.IsPrecedenceOrdered ↔ T.IsPrecedenceOrdered segments) ∧
    ∀ (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε),
      (letI := (D r).topology;
        HasScalarCharacter X.obj.representation (Subgroup.center (G r).Extension).subtype ω) →
      let X₀ := (orderOneToLinear (G r) (D r) ε).obj X
      (d.IsZelevinskySocle ω X ↔ ∃ blocks : BlockFamily, (datum blocks).IsZelevinskySocle X₀) ∧
      (d.IsLanglandsHead ω X ↔ ∃ blocks : BlockFamily,
        (datum blocks).IsPrecedenceOrdered ∧
        (∀ i : Fin d.length, T.IsSegmentHead (segments i) (blocks i)) ∧
        IsIrreducibleHead (datum blocks).induced.representation X₀.representation)

/-- The degree-one regression for Kaplan, Lapid and Zou, Theorem 7.5,
using the ordinary multisegment products over the same local field. -/
def OrderOneMultisegmentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hn : ((1 : ℕ) : F) ≠ 0) (hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity 1 F))
    (H : Fˣ →* Fˣ →* rootsOfUnity 1 F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
    (r : ℕ) (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r),
    OrderOneMultisegmentComparison hn hA K H c D ε d

end Langlands.KazhdanPatterson
