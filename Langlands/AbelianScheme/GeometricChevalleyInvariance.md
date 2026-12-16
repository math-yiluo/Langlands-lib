# Invariance of the geometric Chevalley quotient

`Langlands.AbelianScheme.ChevalleyQuotientInvarianceStatement` combines two
properties of `IsGeometricChevalleyQuotient` and `HasAffineDimension`.
In both, \(G\) is a commutative group scheme over an algebraically closed
field. The quotient maps are smooth surjections to abelian varieties with
smooth connected affine scheme-theoretic kernel.

* `ChevalleyQuotientUniquenessStatement` compares two such maps
  \(q:G\to A\) and \(r:G\to B\). There is a unique isomorphism
  \(e:A\simeq B\) of abelian varieties satisfying \(e\circ q=r\).
  Any two witnesses to the affine dimension of \(G\) give the same number.
* `ChevalleyQuotientBaseChangeStatement` concerns a morphism
  \(\operatorname{Spec}K\to\operatorname{Spec}k\) between spectra of
  algebraically closed fields. The pullback of a quotient is a quotient
  of the same kind. If its original kernel is smooth of relative dimension
  \(\delta\), so is the new kernel. Consequently a witness to the affine
  dimension over \(k\) supplies one of the same dimension over \(K\).

These are the geometric comparisons underlying the use of
\(\delta_s=\dim R_s\) in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§7.1.4–5, printed pp. 111–112. The comparisons concern supplied
quotients and field extensions. Descent to a radicial extension of a
possibly imperfect residue field and semicontinuity are separate issues.

The first comparison uses the vanishing of homomorphisms from the affine
kernel of either map to the other abelian variety, so the two maps have
the same kernel and yield isomorphic fppf quotients. The second uses
compatibility of kernels with pullback, geometric connectedness of the
kernel and stability of smooth relative dimension under base change.
