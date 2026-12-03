import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.LocalField.ResidueNormalization

/-! # Exact indices of local unit power subgroups -/

namespace Langlands.KazhdanPatterson

universe u

/-- Kazhdan–Patterson, Lemma 0.3.2. For `n` nonzero in the local field, the index
    of the `n`-th powers of the integral units is `#μₙ(F) / |n|`, and the index
    in the whole unit group is `n · #μₙ(F) / |n|`. -/
def KPLocalUnitPowerIndexStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ), (n : F) ≠ 0 →
    let 𝒪 := FML.ringOfIntegers F
    let U := (powMonoidHom n : 𝒪ˣ →* 𝒪ˣ).range
    let P := (powMonoidHom n : Fˣ →* Fˣ).range
    let m : ℝ := Nat.card (rootsOfUnity n F)
    let a := LocalField.residueNormalizedAbsoluteValue F (n : F)
    U.FiniteIndex ∧ P.FiniteIndex ∧
      (U.index : ℝ) = m / a ∧ (P.index : ℝ) = (n : ℝ) * m / a

end Langlands.KazhdanPatterson
