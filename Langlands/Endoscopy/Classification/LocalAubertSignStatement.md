# Distinguished-element identity from reductions on the table

`LocalAubertSignStatement` is the finite calculation underlying the use of AGIKMS, Proposition 5.1.2 in §5.4. For every family with a choice of bases, it asserts two results.

1. At every occurrence, the exponent computed from the Jordan triples equals the number of dual pairs in the full diagonal multiset. The exponent adds the paired contribution, the sum of the half-lengths rounded down and the number of equal pairs among the odd middle terms.
2. If the family admits `AubertFamily.Reductions`, every original pairing evaluated at the distinguished Arthur element equals the product of the infinitesimal sign and the original representation sign. This is `AubertFamily.Star` on the same table.

The first assertion is independent of the reduction hypothesis. The second is conditional on the changes of triples and signs in `LocalAubertSign`. Neither assertion identifies the sign of a particular analytic realization of duality.
