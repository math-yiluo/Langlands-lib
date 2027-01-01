# Comparing Levi pairs at a copied completion

`TorusLeviCopyStatement` uses two towers $F\to V\to W$ and $F\to K\to W$
with the same map from $F$ to $W$. Fix a commutative group scheme $T$
over $F$ and a cocharacter $\nu$ of $T$. The comparison `copiedGroupIso`
from the pullback through $V$ to the pullback through $K$ identifies the
two scalar extensions of $\nu$.

Suppose the chains over $K$ and $V$ have presentations by $\nu_K$ and
$\nu_V$, respectively, in the sense of `PresentsTorusLevi`. An ambient
isomorphism over $W$ taking one marking to the other via the comparison
of $T$ induces a unique commuting pair of isomorphisms of the parabolic
and Levi terms, preserving the markings in the Levi terms. The inclusion
of the Levi into the ambient group fails to be an isomorphism on one side
if and only if it does on the other.

Assume further that $V\to W$ is bijective and that every cocharacter
of $(T_K)_W$ comes from $T_K$. Then all rational cocharacters of $T_K$
have central image in the Levi over $K$ if and only if the analogous
condition holds over $V$. For marked maximal tori this is the centrality
test for ellipticity.

This is an internal comparison for Arthur, *A stable trace formula III*,
§7, (7.4) and Lemma 7.2, pp. 98–101. There $V$ is the original completion
and $W$ a copy over the enlarged number field $K$. The additional
hypotheses come from copying the completed field and cocharacter descent
at a full place as in `FullCompletionLeviStatement`. The comparison
combines compatibility of cocharacter pullback along towers with
`TorusLeviTransportStatement` and reflection of isomorphisms and
centrality under extension of fields.
