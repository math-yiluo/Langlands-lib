import Langlands.Global.ArthurTruncationStatement
import Langlands.Global.ArthurSiegelSetsProof

/-! # Pointwise vanishing and idempotence of Arthur's truncation

Arthur 2005, Proposition 13.1(a),(b). The theorem `arthurSiegelSets` supplies one maximal
compact subgroup `K` with `P_0(𝔸) K = G(𝔸)`, compatible with the positive torus of every Siegel
setup, for which `IsTruncationIdempotent` holds for every reflection datum. Forgetting the
covering, partition and decay conjuncts of that bundle gives `TruncationProjectionStatement`. -/

universe u

namespace Langlands.Global.ArthurTruncation

/-- **Arthur 2005, Proposition 13.1(a),(b), for a suitable maximal compact `K`.** The witness `K`
of `arthurSiegelSets`, with its maximality and positive-torus compatibility, satisfies
`IsTruncationIdempotent` for every reflection datum `D` and every bijectivity witness `hρ`. -/
theorem truncationProjection : TruncationProjectionStatement.{u} := by
  intro F _ _ G _ _ T i _ ν hG hi hν
  obtain ⟨K, hK, hmax, hcompat, hbundle⟩ := arthurSiegelSets.{u} F G T i ν hG hi hν
  exact ⟨K, hK, hmax, hcompat, fun D hρ => (hbundle D hρ).2.1⟩

end Langlands.Global.ArthurTruncation
