# Ordinary multiplicities on a Hecke fibre

`HeckeMultiplicityStatement` is the single-group trace expansion used in passing from (3.4.13) to (3.4.14) in Arthur, *The Endoscopic Classification of Representations*, pp. 151–152. Compare Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, pp. 97–98, (4.3.25)–(4.3.26). The endoscopic coefficient enters when summing over the groups. The coefficient here is the ordinary discrete multiplicity before that weighting.

Let `D` be ordinary discrete data. For any map \(q\) on global Hecke classes, let \(T\) be `D.parts q t c`. It consists of the isotypic parts selected at radius \(t\) and image class \(c\) at some admissible level. The operator `D.operator q t c f` compresses the canonical integrated action of \(f\) to the closed span of \(T\). The representation `D.regular` uses the full adelic action on the canonical quotient with the identity intertwiner.

For an isotypic part \(a\), `D.copyOf a` uses the pointed irreducible chosen by `Ordinary.TraceTerm.model`. Write \(m(a)\) for the `finrank` of its intertwiner multiplicity space `D.multSpace a`. Write \(\chi_a(f)\) for the trace of the compression to that single copy. The statement gives the following conclusions.

* If the multiplicity space is finite dimensional, then \(m(a)>0\). Positivity is used only with this finiteness hypothesis.
* Whenever the full compression at \(f\) is trace class, its compressions to the isotypic parts and the chosen copies in \(T\) are trace class. The trace on \(a\) equals \(m(a)\chi_a(f)\), and the family of these terms has unconditional sum equal to the full compression trace.
* If the full compression is trace class for every Hecke test, each selected copy admits a `TestAction` on each prescribed symmetric test space. `D.Realizes` requires topological irreducibility, a unitary intertwining equivalence to that copy, and agreement of the integrated traces there. The Haar measure is the same as for `canonicalIntegratedAction`.

The mathematical ingredients are additivity of trace on the orthogonal sum of the isotypic parts and the identity-twist factorization of an operator in the bicommutant. The chosen unit vector gives a nonzero element of the multiplicity space by the inclusion intertwiner. This formulation uses neither an exhaustion by parameters nor the vanishing of any proper Levi term. It gives unconditional sums without a claim of uniform finiteness over a Hecke type.
