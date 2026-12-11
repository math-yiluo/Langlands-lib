# The fixed locus of a Frobenius twist with étale first leg

`EtaleFirstLegFrobeniusFixedLocusStatement` asserts that a fixed locus with an
étale first leg and a positive model Frobenius twist in the second leg has field
stalks, open rational point maps, and finitely many fixed rational points.

The two legs agree after composition with the fixed locus inclusion. The étale
leg generates the maximal ideal on the support. The stalk estimate in
`ModelFrobeniusStalkContraction` shows that the twisted leg maps into its square.
The map on stalks of the closed immersion gives the same inequality in the
fixed locus. Nakayama's lemma makes the maximal ideal zero. At a rational point
the map to the fixed locus is therefore an isomorphism on stalks, and
quasi-finiteness of the structure map at this point makes its singleton open.

Over an algebraically closed field, each closed point is rational. The union of
these open singletons covers the fixed locus by the Jacobson property. The fixed
locus is compact, so the resulting discrete space is finite, and the fixed
rational points inject into it.
