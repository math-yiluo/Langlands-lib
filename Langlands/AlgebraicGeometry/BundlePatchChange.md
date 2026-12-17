# Pullback and gluing for vector bundles

`Langlands.AlgebraicGeometry.BundlePatchChange` derives functoriality of
the [bundle patch](BundlePatch.md) from composition of module pullbacks.
Let $b:T\to S$ and suppose the diagrams $U'\leftarrow K'\to D'$ over
$T$ and $U\leftarrow K\to D$ over $S$ are related by a morphism
$(u,k,d)$ of spans over $b$. The squares in this morphism need only
commute. In particular the comparison applies to changes of coefficients
on power series discs.

`changeModules` pulls back the two sheaves along $u$ and $d$ and the
overlap map along $k$. The two square comparisons place this last map
between the restrictions of the new sheaves. Pullback preserves finite
local bases and isomorphisms, giving `change` on bundle patches.

The coherence calculation `comp_assoc` uses the associativity law of
the pseudofunctor of module sheaves. `paste` applies that calculation
to identify a composite of two square comparisons with the comparison
along the outside rectangle. Applying `paste` on both sides of a span
gives `compatible`, the commutativity required of the two components
of the isomorphism of patches. Naturality on linear maps follows from
naturality of each square comparison.

Thus `restrictIso` identifies restriction after pullback by $b$ with
`change` after restriction. When both restrictions are equivalences,
`glueIso` transports this identification through their inverses. Its
source is gluing followed by pullback, and its target is pullback of
the patch followed by gluing. The equivalence hypotheses are explicit
and independent of the construction of `change` and `restrictIso`.
