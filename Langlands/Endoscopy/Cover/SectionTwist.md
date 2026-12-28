# Realizing a twisted L-group by a section

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
(2.6.2) and (3.1.4), identifies a central twist with a full subgroup using
a corrected section. `SectionTwistStatement` isolates this identification
for topological extensions.

Let $q:W\to\Gamma$ be a continuous homomorphism with $W$ a $T_1$ topological
group. Give a topological group $H$ a continuous action $\theta$ of $W$ by
automorphisms, and identify its centre topologically and equivariantly with
the analytic dual of the integral $\Gamma$-module $M$ by $j$. In the intended
application $H$ denotes the complex dual group and $\theta$ the pinned action.
The conclusion constructs a `DualExtension` on the ordinary semidirect product
`splitDualRow` with this centre and the standard splitting. The ordinary group
is a topological group and every twist satisfies `CoveredLGroup.Law`.

Let $H\xrightarrow{i} E\to W$ be a group extension of topological groups
with $i$ a topological embedding and the projection continuous.
`HasSectionFactor` requires that a continuous section $p$ act by $\theta$ and
satisfy, for the specified normalized two-cocycle $t$,

$$
p(w)p(v)=i(j(t(q(w),q(v))))p(wv).
$$

There is a unique continuous group isomorphism with continuous inverse from
the twist by $t$ to $E$ given by $(h,w)\mapsto i(h)p(w)$. This is the formula
`RealizesSection`. The isomorphism preserves the inclusion and projection
and sends the standard lift to $p$. Thus when $E$ is the full subgroup, the
subsequent inclusion has image exactly that subgroup.

If another such formula uses $p'$ and $t'$ with $p(w)=i(j(c(w)))p'(w)$ for
a transition cochain $c$, the unique change of coordinates by $c$ intertwines
the two isomorphisms. This is the compatibility needed for independence of
the lift. The action, identification of the centre and section identities
are inputs to this result.
