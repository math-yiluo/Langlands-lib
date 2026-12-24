# Iwasawa covering at the special base point

The comparison of heights in Waldspurger, *Changement de caractéristique et intégrales orbitales pondérées*, §6.9, pp. 1805–1808, uses parabolic decompositions in the new centralizer. `SpecialCoveringStatement` isolates the Iwasawa covering needed to form its local vertices. It is an internal geometric input to that calculation.

Assume the good prime and rank bounds, a realized transport, a chart normalized by the specified words and a position fixed in the sense of this transport. Let the chart restrict to a second chart by a rational inclusion $j$. For any base model of the first chart at this position, the model's integral points $K$ are the full fixer at a special position. For every parabolic $p:Q\to G$ with a rational Levi $l:M\to Q$ satisfying $p\circ l=j$, the assertion is

$$G(F)=p(Q(F))K.$$

`Chart.Restricts.localParabolics` assumes this statement and the existence of at least one such parabolic. It applies `localVertices` to the connected reductive ambient group to obtain a finite nonempty list with distinct parabolic images, complete for this Levi, with the covering for each entry.
