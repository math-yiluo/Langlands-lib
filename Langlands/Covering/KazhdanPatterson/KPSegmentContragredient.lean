import Langlands.Covering.KazhdanPatterson.KPMultisegment
import Langlands.Covering.KazhdanPatterson.GenuineContragredient

/-! # Contragredient segments and multisegments -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The segment presentation `[-b, -a]_{ρ∨}` dual to `[a, b]_ρ`, with the same
step and number of positions. Kaplan, Lapid and Zou, Definition 7.1. -/
noncomputable def KPSegment.contragredient {A : Type uA} [CommGroup A]
    {σ : ∀ s, CentralTwoCocycle (GeneralLinear s F) A}
    {D : ∀ s, LocalSplitData (projection (σ s))}
    {ε : FaithfulCoefficientCharacter A} (Δ : KPSegment.{uF, uA, uV} σ D ε) :
    KPSegment.{uF, uA, uV} σ D ε.inverse where
  rank := Δ.rank
  rank_pos := Δ.rank_pos
  base :=
    letI := (D Δ.rank).topology
    letI := (D Δ.rank).isTopologicalGroup
    Δ.base.contragredient
  exponent := Δ.exponent
  start := 1 - Δ.start - (Δ.length : ℤ)
  length := Δ.length
  length_pos := Δ.length_pos

variable {n : ℕ} {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- `m'` presents the multisegment of contragredient segments of `m` from
Kaplan, Lapid and Zou, §7.2. Compare the supports of the actual dual
presentations with the supports of the supplied cuspidal segments in `m'`. -/
def KPMultisegment.IsContragredient (m : KPMultisegment.{uF, uV} hn hA K H c D ε)
    (m' : KPMultisegment.{uF, uV} hn hA K H c D ε.inverse) : Prop :=
  m'.map (fun Δ => Δ.val.support) = m.map (fun Δ => Δ.val.contragredient.support)

end Langlands.KazhdanPatterson
