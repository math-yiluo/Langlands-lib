# Transport of torsor points along a descent datum

Work over a scheme $S$ with a group scheme $G$. The pseudofunctor in
`Langlands.GroupScheme.TorsorPseudofunctor` uses `reindex` on the actual
scheme torsors and lifts the universe of the arrows. The constructions in
`FppfTorsor.Stack` interpret Mathlib's descent data for this pseudofunctor
on scheme points. They use only the pullback property and the given
pseudofunctor comparisons.

For $a:Z\to X$ over $S$ and a torsor $P$ on $X$, `Pt P a` is the set of
maps from $Z$ to $P$ above $a$. Projection identifies sections of the
restriction of $P$ to $Z$ with `Pt P a`. The inverse in `secEquiv` is the
pullback lift with second coordinate the identity. Thus an arrow between
the restrictions of $P$ and $Q$ along $a$ and $b$ determines a function
`send` on these points. Inserting the inverse of `secEquiv` before applying
the arrow makes `send_id` and `send_comp` follow from the two inverse laws.

For a descent datum `D` on a family $f_i:U_i\to X$, `hom D a b w` is its
transition arrow with the universe lift removed, for $af_i=bf_j$ in Lean's
left-to-right composition order. The lemmas `hom_self` and `hom_comp` follow
from the two corresponding descent axioms. For composition, the two ways
of writing the common map to $X$ are identified using the given equality.

The change of test scheme is the remaining compatibility. `pull_formula`
uses the descent axiom `pullHom_hom` for a general pseudofunctor. The lemma
`hom_pre` removes the lift and expresses the resulting transition along
$t: T\to Z$ as the composite of the forward comparison, the reindexed
transition, and the backward comparison. The identities `cmp_inv` and
`cmp_hom` express how the comparisons interact with projection.
`pre_proj` checks the lifted point by comparing the two pullback
coordinates. Applying `reindex_map_projection` to the middle map now gives
`send_pre`, so transport commutes with precomposition by $t$.
