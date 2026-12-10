# Existence of a minimal parabolic pair

`MinimalParabolicPairExistenceStatement` says that every linear real reductive
group `R : RealReductiveGroup 𝔸 G` has a parabolic pair `P : ParabolicPair R`
with `P.IsMinimal`. The file states the proposition and does not prove it.

## The Lean statement

The quantifiers are those of the other statements about real reductive groups in
this directory: a finite-dimensional real algebra `𝔸` with its module topology, a
topological group `G`, and `R : RealReductiveGroup 𝔸 G`, with universes `u` for
`𝔸` and `v` for `G`. The conclusion is `∃ P : ParabolicPair R, P.IsMinimal`.

`ParabolicPair.IsMinimal` (module
`Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement`)
says that every `†`-fixed element of the real Lie algebra `𝔤 = R.lieAlgebra` that
commutes with the split part `P.splitPart` lies in it. Since `P.splitPart` is
itself a commutative space of `†`-fixed elements of `𝔤`, this says that the split
part is a maximal commutative subspace of `𝔭 = {X ∈ 𝔤 | X† = X}`.

A `ParabolicPair R` (module `Langlands.Representation.RealReductive.Parabolic`)
consists of the split part `𝔞` and a regular element `H₀ ∈ 𝔞` whose centralizer
in `𝔤` is the centralizer of `𝔞`, together with the condition that `𝔞` contains
every `†`-fixed element of `𝔤` that commutes with the centralizer of `𝔞`. A
witness of the statement therefore supplies both a maximal commutative subspace
of `𝔭` and a regular element of it.

## Source

Wallach, *Real Reductive Groups I* (1988), §2.1.6, printed pp. 44–45. There `𝔞`
is a subspace of `𝔭` that is maximal subject to being an abelian subalgebra of
`𝔤`; such a subspace exists because `𝔤` is finite-dimensional. Each `H ∈ 𝔞` is
self-adjoint, so `ad H` is diagonalizable and `𝔤` is the sum of the restricted
root spaces `𝔤^μ`, `μ ∈ 𝔞*`. The set `Φ(𝔤, 𝔞)` of nonzero `μ` with `𝔤^μ ≠ 0` is
finite, and Wallach fixes `H₀` in
`𝔞' = {H ∈ 𝔞 | μ(H) ≠ 0 for all μ ∈ Φ(𝔤, 𝔞)}`, the complement of finitely
many hyperplanes. Such an `H₀` and `𝔞` have the same centralizer in `𝔤`, which
is the regularity condition of `ParabolicPair`.

For a maximal commutative subspace `𝔞` of `𝔭` the remaining field of
`ParabolicPair` holds as well: a `†`-fixed element of `𝔤` that commutes with the
centralizer of `𝔞` commutes in particular with `𝔞`, since `𝔞` is commutative, and
so lies in `𝔞` by maximality. The pairs with maximal split part are the minimal
parabolic pairs of Wallach §2.2.6–2.2.7, printed pp. 50–51.

## Use

Casselman's theorem on `X/𝔫X` and the Jacquet module `X^*[𝔫]` of Wallach §4.1–4.2
are stated for a minimal parabolic pair. To apply them to every finitely
generated admissible `(𝔤, K)`-module, as in the proof of Wallach's Theorem 4.2.1
(printed p. 112), one needs a minimal pair for an arbitrary group, which is what
this statement provides.
