import Langlands.Ngo.Nonstandard.HaarTransport
import Mathlib.GroupTheory.Index
import Mathlib.Basic.Complex.Basic

/-! # Compact subgroup volumes for compatible Haar measures -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Ngo.Nonstandard

/-- Contribution of the kernel to an index when the smaller subgroup embeds. -/
def KernelIndexStatement {G H : Type*} [Group G] [Group H] (f : G →* H)
    (L U : Subgroup G) : Prop :=
  L ≤ U → Set.InjOn f (L : Set G) →
  L.relIndex U = Nat.card ↥(U ⊓ f.ker) * (L.map f).relIndex (U.map f)

/-- The ratio of the volumes of arbitrary compact opens detects compatibility of
Haar measures. Neither subgroup has to map into the other. -/
def HaarIndexStatement {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (f : G →* H) (U : OpenSubgroup G) (V : OpenSubgroup H) (μ : Measure G) (ν : Measure H) : Prop :=
  (∃ L : OpenSubgroup G, IsCompactOpenIso f L) →
  IsCompact (U : Set G) → IsCompact (V : Set H) → μ.IsHaarMeasure → ν.IsHaarMeasure →
  let I := U.toSubgroup.map f
  let a := I.relIndex V.toSubgroup
  let b := Nat.card ↥(U.toSubgroup ⊓ f.ker) * V.toSubgroup.relIndex I
  0 < a ∧ 0 < b ∧
    (MatchesHaar f μ ν ↔ (a : ℝ≥0∞) * μ (U : Set G) = (b : ℝ≥0∞) * ν (V : Set H))

/-- When the two counts include their respective compact subgroup volumes, the
balanced equality of counts is equivalent to equality of the orbital factors. -/
def HaarCountStatement {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (f : G →* H) (U : OpenSubgroup G) (V : OpenSubgroup H) (μ : Measure G) (ν : Measure H) : Prop :=
  IsCompact (U : Set G) → IsCompact (V : Set H) → MatchesHaar f μ ν →
  let I := U.toSubgroup.map f
  let a := I.relIndex V.toSubgroup
  let b := Nat.card ↥(U.toSubgroup ⊓ f.ker) * V.toSubgroup.relIndex I
  ∀ M N x y : ℂ, M = (μ (U : Set G)).toReal * x → N = (ν (V : Set H)).toReal * y →
    ((a : ℂ) * M = (b : ℂ) * N ↔ x = y)

end Langlands.Ngo.Nonstandard
