# Finitely many Levi classes in a regular conjugacy class, split rank at most one

`Langlands.RealReductive.LeviClassRepresentativesRankOneStatement R` is

`R.HasSplitRankAtMostOne → LeviClassRepresentativesStatement R`,

the statement `LeviClassRepresentativesStatement` of the module
`InducedCartanCharacterReductionStatement` (one of the four parts of item S14.6 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md))
with the one extra hypothesis `R.HasSplitRankAtMostOne` on `R` (module `SplitRankOne`): every
θ-stable Cartan subalgebra `𝔥` of `R` satisfies `R.splitRank 𝔥 ≤ 1`, that is
`dim(𝔥 ∩ 𝔭) - dim 𝔞_G ≤ 1`, where `𝔞_G = R.lieSplitComponent` is the Lie algebra of the split
component `A_G`. Nothing else changes: the definition is the implication, at the same universe
parameters `u` (of the ambient algebra `𝔸`) and `v` (of the group `G`), and its conclusion is
the published statement for the same `R`.

That conclusion reads: if `R` has connected real points, then for every parabolic pair
`P = MAN` of `R` and every `g ∈ ⁰G` that is regular in `G`, there is a finite set `s` of elements
of `MA = P.leviSubgroup` that is a set of representatives (`P.IsLeviClassRepresentatives g s`):
every element of `s` is `⁰G`-conjugate to `g`, every element of `MA` that is `⁰G`-conjugate to
`g` is `MA`-conjugate to an element of `s`, and distinct elements of `s` are not
`MA`-conjugate.

## The groups and parabolic pairs that occur

This section is mathematical background. It uses standard structure theory, which the Lean
definition neither uses nor proves.

For such an `R` there are at most two conjugacy classes of θ-stable Cartan subalgebras: those
with split part `𝔞_G` (compact modulo `𝔞_G`) and those whose split part has dimension
`dim 𝔞_G + 1`. A parabolic pair `P = MAN` either has `𝔞 = 𝔞_G`, so that `MA = G` and the
elements of `MA` that are `⁰G`-conjugate to `g` form a single `MA`-class; or it is minimal, with
`dim 𝔞 = dim 𝔞_G + 1` and `M` compact. In the second case the centralizer in `𝔤` of a regular
element of `MA` is a Cartan subalgebra `𝔱 ⊕ 𝔞` with `𝔱` maximal abelian in the Lie algebra of
the compact group `M`; these are all `M`-conjugate, and the finiteness reduces to that of the
Weyl group of the corresponding Cartan subgroup of `G`.

## Source

The finiteness is the one used in Knapp, *Representation Theory of Semisimple Groups: An
Overview Based on Examples* (1986), §X.3, printed pp. 352–353, for the sums over Weyl cosets and
over the Cartan subgroups of `MA`, as recorded on the page of
`InducedCartanCharacterReductionStatement`. The rank-one restriction is derived: it adds the
hypothesis `R.HasSplitRankAtMostOne` to that statement and changes nothing else.
