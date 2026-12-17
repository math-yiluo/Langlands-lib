# Scheme models for fppf sheaf torsors

Let $G$ be an affine, flat group scheme locally of finite presentation
over a scheme $S$. In `PresheafTorsor.Quotient`, a `PresheafTorsor.Fppf G`
is a sheaf on the big fppf site over $S$ with a simply transitive left
action and local sections for the fppf topology.

`PresheafTorsor.Fppf.RepresentabilityStatement` asks that every such
sheaf be represented by an $S$-scheme $X$ whose structure morphism is
affine, flat, locally of finite presentation and surjective. The
representability witness consists of natural bijections between
$S$-morphisms to $X$ and sections of the sheaf. There is no choice of
an étale trivializing cover in the hypotheses.

This formulation comes from the essential image criterion in
`TorsorQuotientComparison`. The sheaf action can be transported along
the bijections using `PresheafTorsor.Action.realize`. The condition
on the structure morphism then gives a scheme torsor.

For any $G$-scheme $Z$ over $S$, assume the representability statement.
`FppfTorsor.QuotientObject.toSheaf_isEquivalence` applies the statement
to the underlying sheaf torsor of each pair with an equivariant map to
$Z$. The resulting model satisfies `essImage_toSheaf_iff`, so `toSheaf`
is essentially surjective. Together with its full faithfulness this
gives `FppfTorsor.QuotientObject.sheafEquivalence`. The forward functor
sends the torsor and the equivariant map to their functors of points.
