import Langlands.Covering.KazhdanPatterson.OrderOneCover
import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts

/-! # Comparison of covered and linear segment representations in degree one -/

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

universe u

/-- In degree one a cuspidal segment has step one and identifies with the
ordinary segment beginning at its first factor. The identified segment has
the same member classes, socle and cosocle after projection transport. -/
def OrderOneSegmentComparison
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hn : ((1 : ℕ) : F) ≠ 0) (hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity 1 F))
    (H : Fˣ →* Fˣ →* rootsOfUnity 1 F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) : Prop :=
  let F₀ := AllFieldBZ.LocalFieldPackage.ofField F
  let T : F₀.TopologicalData := LocalFieldData.ofInstances F
  letI : TopologicalSpace F₀.Carrier := T.topology
  let G := fun s : ℕ => (K s).pointwiseMul (determinantTwist H c)
  let k := Δ.val.rank
  let r := Δ.val.degree
  let toBlock := orderOneToLinear (G k) (D k) ε
  let toLinear := orderOneToLinear (G r) (D r) ε
  Δ.val.exponent = 1 ∧
    ∃ A : SupercuspidalRep.{u, u} (F := F₀.Carrier) (n := k),
      Nonempty (A.obj ≅ toBlock.obj (Δ.val.member 0)) ∧
      let S : T.Segment.{u, u} :=
        { base := ⟨k, Δ.val.rank_pos, A.isoClass⟩
          length := Δ.val.length
          length_pos := Δ.val.length_pos }
      (∀ i : Fin S.length,
        Nonempty ((T.segmentFactor S A i).obj ≅ toBlock.obj (Δ.val.member i))) ∧
      ∀ (ω : Subgroup.center (G r).Extension →* ℂˣ)
        (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε),
        (letI := (D r).topology;
          HasScalarCharacter X.obj.representation (Subgroup.center (G r).Extension).subtype ω) →
        (IsKPSegmentSocle hn hA K H c D ε Δ.val ω X ↔ T.IsSegmentSocle S (toLinear.obj X)) ∧
        (IsKPSegmentHead hn hA K H c D ε Δ.val ω X ↔ T.IsSegmentHead S (toLinear.obj X))

/-- The degree-one regression for the segment representations of
Kaplan, Lapid and Zou, Proposition 7.2, and Zelevinsky, §§3.1 and 9.1. -/
def OrderOneSegmentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hn : ((1 : ℕ) : F) ≠ 0) (hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity 1 F))
    (H : Fˣ →* Fˣ →* rootsOfUnity 1 F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε),
    OrderOneSegmentComparison hn hA K H c D ε Δ

end Langlands.KazhdanPatterson
