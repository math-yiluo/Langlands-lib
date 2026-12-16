# Equivariant sections on a patch

For a `Patch G i j` with torsors $P,Q$ on $U,D$ and overlap
identification $e:i^*P\to j^*Q$, let $Z$ be an $S$-scheme with left
$G$-action. A `Patch.Section` consists of equivariant maps $P\to Z_U$
and $Q\to Z_D$ agreeing on $K$ via $e$. The equality `comm` is tested
after projection to $Z$. This suffices because the two maps to $Z_K$
are over $K$ and a map into a fibre product is determined by its projections.

`Section.precomp` transports such pairs contravariantly along arrows of
patches. The commutative square for the torsor isomorphisms proves that
the transported maps still agree. The identity and composition laws
follow from the corresponding laws on each piece.
`EquivariantMap.restrictPatch` restricts a global equivariant map to the
two pieces. The overlap equation follows from `restrictPatch_e_fst`,
which identifies both projections to the global torsor, and from the
projection formula for pullback of a map. Restriction commutes with
precomposition by an equivariant isomorphism.

## Gluing assertion

`FppfTorsor.CartierSectionStatement` states that for a flat group scheme
$G$, a fixed fppf $G$-torsor, an affine $S$-scheme $Z$ with $G$-action
and a square satisfying `IsCartierPatch`, the restriction on equivariant
maps is bijective. This file states this assertion without proving it.

The assertion is derived from the affine target case of A. Bouthier and
K. Česnavičius, *Torsors on loop groups and the Hitchin fibration*, arXiv
copy p. 22, Proposition 2.2.12, `bouthier-cesnavicius-2022-loop-torsors`,
SHA-256 `ec4b02a2b0821c28646c94699fa4b7eae24c5a07ed48ed1baecf1004934564b7`.
On affine charts of the base with a local equation, the hypotheses on
derived completions follow as in `TorsorCartierPatch`. The flat source
of the proposition is the total space of the torsor, with the pullback
of $Z$ as its affine target. The analogous uniqueness applied to the flat
product of $G$ and the torsor tests the action diagram. Uniqueness also
allows comparisons on smaller charts and gluing across the base.
