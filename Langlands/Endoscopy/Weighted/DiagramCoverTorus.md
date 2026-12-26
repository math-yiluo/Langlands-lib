# The preimage of a torus model in a central cover of the derived integral group

`exists_coverTorus` attaches to a maximal torus of \(H\) a relative maximal torus of the
reductive model \(L\) of a group \(C\) mapping to \(H\) through a central isogeny onto the
integral derived subgroup.

## Statement

Let \(M\) be a reductive integral model of \(H\) over \(\mathcal O_F\), and
\(j:\mathcal D'\to M\) a closed normal subgroup, reductive with semisimple geometric fibres,
whose fppf quotient \(q:M\to Q\) is a relative torus (the data of `relativeDerivedGroup`). Let
\(L\) be a reductive model of \(C\), \(p:L\to\mathcal D'\) a central isogeny, and
\(\varphi:L\to M\) a model homomorphism extending \(f:C\to H\) with \(\varphi=j\circ p\). Let
\(t:T\to H\) be a maximal torus with a reductive model \(\mathcal T\) and a model homomorphism
\(\varphi_T:\mathcal T\to M\) extending \(t\). Then there is a relative torus
\(i':T''\to L\), closed and maximal on every fibre, such that for every
\(c\in C(\bar F)\)
\[
 f(c)\in t\big(T(\bar F)\big)\iff \text{the point of }L(\bar F)\text{ given by }c
 \text{ lies in } i'\big(T''(\bar F)\big),
\]
the points of \(L(\bar F)\) being identified with \(C(\bar F)\) by `L.genericPointMulEquiv`.

## Proof

* `IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus` shows that \(\varphi_T\) is a
  closed fibrewise maximal subgroup, and \(\mathcal T\) is a relative torus
  (`relativeTorus_of_commutative_reductive`).
* The intersection \(\mathcal A=\mathcal T\times_M\mathcal D'\)
  (`commutativeSubgroupIntersection`) is a relative torus
  (`relativeTorus_relativeDerivedIntersection`), closed (`isClosedSubgroup_commutativeSubgroupIntersectionSnd`)
  and fibrewise maximal (`isFibrewiseMaximalTorus_relativeDerivedIntersection`) in
  \(\mathcal D'\).
* The kernel of \(p\) is central and flat and \(p\) is an fppf quotient by it, so
  `relativeCentralQuotient` supplies the preimage torus \(i':T''\to L\) of \(\mathcal A\), closed
  and fibrewise maximal, whose points are the points of \(L\) mapping into \(\mathcal A\).
* Over every test object, a point \(x\) of \(L\) lies in \(i'(T'')\) iff \(p(x)\) lies in
  \(\mathcal A\), iff \(j(p(x))\) lies in \(\varphi_T(\mathcal T)\), because \(j\) is a
  monomorphism and the range of \(\mathcal A\to M\) is the intersection of the two ranges
  (`range_commutativeSubgroupIntersection`).
* On \(\bar F\)-points the generic point equivalences of \(L\), \(M\) and \(\mathcal T\) are
  natural for \(\varphi\) and \(\varphi_T\) (`genericPointMulEquiv_naturality`), which turns this
  into the stated equivalence.
