# Neutral points over a finite field

Let \(G\) be a commutative group scheme locally of finite type over a finite
field \(k\). Write \(H\) for `finiteTypeIdentityComponent G.toGrp`. The
group `geometricPoints` is \(G(\bar k)\), where points are morphisms from
the spectrum of the field over \(k\). The map `neutralInclusion` comes
from \(H\to G\). We define `componentGroup` by dividing \(G(\bar k)\)
by its image and denote the projection `componentProjection` by \(c\).
This definition uses the subgroup directly. Identifying its cosets with
the connected components of \(G_{\bar k}\) is a separate comparison.

`NeutralPointStatement` asserts the following facts.

* \(H\) is quasi-compact over \(k\).
* The discrete Galois module of geometric points of \(G\), expressed as
  `twistModule`, is smooth. This means that point stabilizers are open.
* Every element of \(\ker c\) has finite order. For geometric Frobenius
  \(\sigma\) on coefficients, each \(x\in\ker c\) can be written as
  \(h(\sigma h)^{-1}\) with \(h\in\ker c\).
* \(H(k)\) is finite. Extension of scalars followed by inclusion gives
  a bijection from \(H(k)\) to \((\ker c)^\sigma\).

These are auxiliary assertions for the use of Lang's theorem and the
factor \(\lvert P^0(k)\rvert\) in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §8.1.6 and §§8.1.9–13, pp. 138–140. Quasi-compactness
of the neutral group allows finite type arguments on that group even
when \(G\) has infinitely many components. The torsion assertion concerns
only the kernel, as needed for twists of finite order.
