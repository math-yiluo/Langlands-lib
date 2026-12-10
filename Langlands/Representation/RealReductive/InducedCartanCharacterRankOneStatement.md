# Characters of induced representations on Cartan subgroups in split rank at most one

`Langlands.RealReductive.InducedCartanCharacterRankOneStatement R` is

`R.HasSplitRankAtMostOne → InducedCartanCharacterStatement R`,

the statement `InducedCartanCharacterStatement` of the module of the same name (item S14.6 of
the [real reductive groups design](../../../notes/representation/real-reductive-groups-design.md))
with the one extra hypothesis `R.HasSplitRankAtMostOne` on `R` (module `SplitRankOne`): every
θ-stable Cartan subalgebra `𝔥` of `R` satisfies `R.splitRank 𝔥 ≤ 1`, that is
`dim(𝔥 ∩ 𝔭) - dim 𝔞_G ≤ 1`, where `𝔞_G = R.lieSplitComponent` is the Lie algebra of the split
component `A_G`. Nothing else changes: the definition is the implication, at the same universe
parameters `u`, `v`, `w` (`w` is the universe of the Hilbert spaces of the representations `δ`
of `M`), and its conclusion is the published statement for the same `R`. The hypotheses
(connected real points, the parabolic pair, the basic data `(δ, ν)`, the regular characters
`Θ_δ` and `Θ` and the character `χ` of `A_G`) and the conclusions (a) and (b) are described on
the page of `InducedCartanCharacterStatement`.

## The parabolic pairs that occur

This section is mathematical background for a proof. It uses standard structure theory, which
the Lean definition neither uses nor proves.

Let `P = MAN` be a parabolic pair of such an `R`, with split component `𝔞 = P.splitPart`. The
split part `𝔞_G` of the centre of `𝔤` lies in `𝔞` (field `mem_splitPart` of `ParabolicPair`).
A θ-stable Cartan subalgebra `𝔥` of the θ-stable reductive subalgebra `𝔩 = 𝔷_𝔤(𝔞)` contains
the centre of `𝔩`, hence `𝔞`, and is a θ-stable Cartan subalgebra of `𝔤`; so
`dim 𝔞 ≤ dim(𝔥 ∩ 𝔭) ≤ dim 𝔞_G + 1`. There are two cases.

* `𝔞 = 𝔞_G`. Then `MA = Z_G(A) = G` and `N = 1`: the induced representation is `δ ⊗ e^ν` on
  `G = MA`, and (b) compares the character of `π_{δ,ν}` with that of `δ` on `⁰G`.
* `dim 𝔞 = dim 𝔞_G + 1`. Then `𝔞` is a maximal abelian subspace of `𝔭` (modulo `𝔞_G`), so the
  centralizer of `𝔞` in `𝔭` is `𝔞` itself and the Lie algebra of `M` lies in `𝔨`. The parabolic
  pair is minimal and `M` is compact, and `δ` is an irreducible representation of the compact
  group `M`.

This is the situation of the design note's section on the rank-one proofs of WP14: induction
from a minimal parabolic subgroup with compact `M`.

## Source

The formula is that of Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
Examples* (1986), §X.3, (10.20)–(10.27), printed pp. 347–353 (connected linear semisimple
groups), as recorded on the page of `InducedCartanCharacterStatement`. The rank-one restriction
is derived: it adds the hypothesis `R.HasSplitRankAtMostOne` to that statement and changes
nothing else.
