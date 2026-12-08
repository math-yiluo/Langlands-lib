import Langlands.ClassFieldTheory.Global.IdeleCohomology
import Langlands.ClassFieldTheory.Global.LocalPowerIndex
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover
import Langlands.Global.Arithmetic.SUnitIndex

/-! # Detection of powers of S-units in the rank-two example -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global
open Langlands.ClassFieldTheory.Global (ideleCoordinate localPowers)
open Langlands.Global.Arithmetic.SUnitIndex (sUnits)
open scoped NumberField

universe u

/-- In the setting of §II.3, the map from `S`-units modulo `n`-th powers to the local
    power classes at `S` is injective. This is the arithmetic condition needed when
    prescribing the character on the rational intersection by its factors at `S`. -/
def KPSUnitPowerDetectionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (n : ℕ) [NeZero n], (primitiveRoots n K).Nonempty →
    ∀ (S : Finset (FinitePlace K)),
      IsPrincipalIdealRing (Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K) →
      (∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) →
      ∀ e : sUnits K S,
        (∀ v ∈ S, ideleCoordinate v
          (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K (e : Kˣ)) ∈ localPowers v n) ↔
          ∃ b : sUnits K S, b ^ n = e

end Langlands.KazhdanPatterson
