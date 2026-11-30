# Jacquet nonvanishing for separated positive-level split types

Module `Langlands.BushnellKutzko.SplitTypeJacquet.SeparatedJacquet`. The space is `V = F^n`
and `GL_n(F)` is identified with `Aut_F(V)`.

- `exists_aut_intertwiner_of_containsType`: let `π` be a smooth representation of `GL_n(F)`
  containing a smooth representation `ρ₀` of a subgroup `K` (`ContainsType`), and let `ρ` be
  a representation of a subgroup `J` of `Aut_F(V)` such that the pair `(J, ρ)` is isomorphic
  to the transport of `(K, ρ₀)` (`IsPairIsomorphic`). Then there is a nonzero `J`-map from
  `ρ` to `π`.
- `jacquet_of_separatedFactors`: assume `BetaExtensionTwistStatement` and `0 < n`. Let
  `[𝔄, s, 0, β]` be a simple stratum in `End_F(V)` with a choice of defining sequence, `θ` a
  simple character of `H¹(β, 𝔄)`, `η` its Heisenberg representation, `κ` a `β`-extension of
  `η` to `J = J(β, 𝔄)`, and `ξ` a representation of `J`, trivial on `J¹(β, 𝔄)` and on a
  congruence subgroup (`IsSmoothRepresentation`). Let `π` be a smooth representation of
  `GL_n(F)` with a nonzero `J`-map from `κ ⊗ ξ` to `π`. Put `E = F[β]`, let `𝓒` be the
  chain of `𝔄` as a chain of `𝔬_E`-lattices, of period `e`, and let `a` be cuspidal layer
  data on `𝓒` such that the restriction of `ξ` to `U(𝔅)` is equivalent to `a.inflation`.
  If for some `0 < j < e` the factor classes satisfy `a.factorClass i ≠ a.factorClass i'`
  whenever `i < j ≤ i'`, then `HasProperJacquetModule π` holds.

Proof of `jacquet_of_separatedFactors`. `E` is given its structure of local field as a
finite extension of `F`, and its integers are identified with the integral closure of
`𝒪[F]` in `E` (`subfieldIntegerEquiv`). The inflation `a.inflation` is irreducible
(`isIrreducible_inflation` of the module `CentralizerCoordinates`), hence so is `ξ`.
`BetaExtensionTwistStatement` gives that `κ ⊗ ξ` is irreducible and that its
self-intertwining set is `J · I · J`, where `I` is the set of elements of the centralizer of
`β` intertwining `ξ | U(𝔅)`; by `intertwines_inflation_iff`, `I` is the image of the
self-intertwining set of `a.inflation`. With `isTypeContraction_zetaE`,
`intertwines_cut_and_support` gives that `ζ_E = zetaE j` intertwines `κ ⊗ ξ` and that every
element `y` of the upper group of `cutF j` which intertwines `κ ⊗ ξ` with
`ζ_E y ζ_E⁻¹ ∈ J` lies in `J`. The tensor product `κ ⊗ ξ` is trivial on a congruence
subgroup because `κ` and `ξ` are. `jacquet_of_cut_support` concludes.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), proof of (8.3.3), printed pp. 291–295 (PDF pp. 303–307). A split type of level
`(x, 0)`, `x > 0`, is `ϑ = κ ⊗ σ` on `J(β, 𝔄)` with `σ` inflated from a tensor product of
cuspidal representations of the factors of `U(𝔅)/U¹(𝔅)`, printed pp. 290–291 (PDF
pp. 302–303); `a.inflation` is this `σ` on `U(𝔅)`. `BetaExtensionTwistStatement` is
(5.3.2), printed p. 176 (PDF p. 188). The book first groups equal factors into blocks,
(8.3.6), printed p. 292 (PDF p. 304), and passes to a cover on an order `𝔅'` of period two
by (8.3.5); the first block then carries one cuspidal class and the second block the
others. The hypothesis on the factor classes across the cut `j` is this separation, stated
for a cut of the given chain; no cover is formed here, and the type is `κ ⊗ ξ` on
`J(β, 𝔄)` throughout. The conclusion is the nonvanishing of a proper Jacquet module, the
first assertion of (8.3.3), printed p. 291 (PDF p. 303). `HasProperJacquetModule` allows
any conjugate of a proper standard block parabolic, and the theorem does not identify the
representation of the Levi subgroup on the Jacquet module.
`exists_aut_intertwiner_of_containsType` is internal to the Library.
