# Comparing translations on normalization families

`RelativeLift.Lifts.equivariantFamily` constructs an equivariant normalization
from translations of an ordinary normalization lifting the translations of
a relative group action. The extra hypothesis for the group law is a
universal normalization family for $(W\times_X W)\times_X Y$. This internal
construction implements the rigidity argument for the lifting criterion.

## Lifts as cartesian comparisons

Let $P$ be translations on $Y$ with parameter $U$, and $M$ an ordinary
normalization with source $Z$ and parameter $S$. `Lifts M P F` says that
translations $F$ on $Z$ preserve the map to $S$ and commute with the map
to $Y$ over the translations $P$. For finite étale $U\to X$ and locally
finite type quasi-compact $Y\to A$, consider the product normalization
and its twist by the automorphism $(u,y)\mapsto (u,P(u,y))$.

`Lifts.cart` uses the automorphism of $U\times_X Z$ attached to $F$ to
produce a cartesian arrow from the twist to the ordinary product over
$\mathrm{id}_S$. Compatibility gives commutativity, and the square over
$S$ is a pullback since both horizontal arrows are isomorphisms.
Conversely `lifts_of_cart` takes a cartesian arrow over the identity. Its
source map is an isomorphism and commutes with the maps to the product
cover. This makes it an automorphism over $X$ fixing the first factor.
Its second component recovers the required translations.

## Rigidity and multiplication

Given a universal normalization for $U\times_X Y$, `Lifts.unique` deduces
pointwise equality of two lifts from uniqueness of cartesian arrows over a
fixed map. `Lifts.naturality` compares the two composites obtained by
applying a cartesian change of parameter before or after the translation
isomorphism. The same uniqueness shows they agree, giving equivariance.

For $U=W\times_X W$, use the translations on $Y$ parametrized by the
product $w_1w_2$. The original lift evaluated at $w_1w_2$ and the
successive lifts evaluated at $w_2$ then $w_1$ both lift these translations,
by the action law on $Y$. Their equality gives `Lifts.mul`. The action
construction from `Translations` then supplies the unit law and the scheme
action. `action_lifts` also records that every equivariant family already
gives such a lift for the parameter $W$.
