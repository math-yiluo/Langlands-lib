import Langlands.BushnellKutzko.NestedBetaExtensionInductionReduction
import Langlands.BushnellKutzko.NestedHeisenbergDegreeProof

/-!
# Transporting a `β`-extension along nested orders (BK93 (5.2.5), existence and (iii))

This file proves `NestedBetaExtensionInductionStatement` (`nestedBetaExtensionInduction`). The
module `NestedBetaExtensionInductionReduction` derives it from the degree formula
`NestedHeisenbergDegreeStatement` (BK93 (5.1.17)), and the module `NestedHeisenbergDegreeProof`
proves that formula.
-/

namespace Langlands.BushnellKutzko

universe uF uV uW₁ uW₂ uX

/-- **BK93 (5.2.5), existence and (iii), for nested orders.** For simple strata
`[𝔄₁, n₁, 0, β]` and `[𝔄₂, n₂, 0, β]` with nested lattice chains, compatible simple characters,
Heisenberg representations `η₁`, `η₂` and a `β`-extension `κ₁` of `η₁`, there is an extension
`κ₂` of `η₂` to `J(β, 𝔄₂)` such that `κ₁ | U(𝔅₂) J¹(β, 𝔄₁)` and `κ₂` coinduce equivalent
representations of `U(𝔅₂) U¹(𝔄₂)`. -/
theorem nestedBetaExtensionInduction :
    NestedBetaExtensionInductionStatement.{uF, uV, uW₁, uW₂, uX} :=
  nestedBetaExtensionInduction_of_degree nestedHeisenbergDegree

end Langlands.BushnellKutzko
