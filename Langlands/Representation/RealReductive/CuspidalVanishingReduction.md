# From evaluation on the identity component to vanishing

The proof of `CuspidalVanishingReductionStatement` isolates the
translation argument in Wallach, *Real Reductive Groups I* (1988),
§7.6.6, printed p. 257. Its hypothesis is the split orbital evaluation
statement on $H=G^\circ$.

For $a\in G$, the left translate $F(x)=f(ax)$ is again a full group
cusp form by `CuspidalTranslation`. Thus it suffices to show $F(1)=0$
for every full group cusp form. This allows $a$ to range over all
components of $G$.

By `IsFullGroupCuspForm.identityComponent`, the restriction to $H$ is a
full group cusp form there. In particular ${}^0H=H$ and the restriction
is Schwartz in some Iwasawa coordinates. The group $H$ has inner type
by connectedness. A compact Cartan subalgebra for $H$ would give one
for $G$ by `isCompactCartan_identityComponentSubalgebra`, contradicting
the hypothesis. Finally `hasVanishingSplitOrbitalIntegrals` gives the
required vanishing of the split orbital integrals of the restriction.
Applying the assumed evaluation statement gives $F(1)=0$, as desired.
