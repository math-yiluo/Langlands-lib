# Proof of the open kernel and fixed power assertions

`FixedPower.powers` proves [FixedPower.Statement](FixedPower.md), whose
type is the statement itself. The proof gives lattice descriptions of the
two properties used in the p-adic construction of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.9,
pp. 1252–1253. Write \(T\) for the dual torus
\(\operatorname{Hom}(Y,\mathbb C^\times)\) of the cocharacter lattice
\(Y\), with the topology of pointwise convergence from `TwistedTerms`, and
\(\operatorname{Ann}(B)\) for the subgroup of characters trivial on a
sublattice \(B\).

## Differences of lattices

For a root datum automorphism \(g\), write \(\Delta_g B\) for the image
of a sublattice \(B\) under the difference of the identity and the
coweight map of \(g\). Since `dualAction` acts on characters by
precomposition with the coweight map, a character \(t\) kills
\(\Delta_g B\) exactly when
\(t/(g t)\) kills \(B\). The kernel of `DualTwist.difference` is
therefore \(\operatorname{Ann}(\Delta_\theta Y)\). By
`dualNeutral_latticeAnnihilator`, its identity component is
\[
  T^{\theta,0}=\operatorname{Ann}(P),\qquad
  P=\operatorname{sat}(\Delta_\theta Y).
\]

## Open kernels

The lattice \(P\) is finitely generated; choose a finite spanning set.
By `mem_latticeAnnihilator_span`, a character lies in \(T^{\theta,0}\)
exactly when it is trivial at each element of this set. Evaluation at
each such element is a continuous character of \(T\) trivial on
\(T^{\theta,0}\), so it descends to a continuous character of the first
torus \(T/T^{\theta,0}\), and these finitely many characters have trivial
common kernel. The kernel of a continuous homomorphism \(\chi\) from a
nonarchimedean group into the first torus is therefore the finite
intersection of the kernels of the composites with these characters.
Each of these kernels is open by
`Langlands.isOpen_ker_of_continuous_complex_character`.

## Fixed powers

Writing \(Q\) for the coroot lattice, set
\[
  B=\Delta_\theta Q+\sum_{g\in\Gamma}\Delta_{\sigma(g)}P.
\]
By `dualCentre_eq_latticeAnnihilator` the dual centre is
\(\operatorname{Ann}(Q)\), so the class of \(t\in T\) has trivial
differential exactly when \(t\) kills \(\Delta_\theta Q\). Its class is
fixed by \(g\) exactly when \(t/(\sigma(g)t)\in\operatorname{Ann}(P)\),
that is, when \(t\) kills \(\Delta_{\sigma(g)}P\). Hence the inverse image
in \(T\) of the fixed part of the kernel of the differential is
\(\operatorname{Ann}(B)\).

Put \(n=[\operatorname{sat}(B):B]\). This depends only on \(\theta\) and
\(\sigma\), and it is finite and positive by
`isFiniteRelIndex_latticeSaturation`. Let \(t\) represent a given fixed
point \(z\) of the kernel of the differential. Every element \(y\) of
\(\operatorname{sat}(B)\) has \(ny\in B\), so \(t^n\) kills
\(\operatorname{sat}(B)\). The private lemma `log_vanishing` of
`Langlands.Endoscopy.Weighted.DualNeutralAnnihilatorProof` then gives an
additive map \(\ell:Y\to\mathbb C\) vanishing on \(B\) with
\(\exp\ell(y)=t^n(y)\) for all \(y\).

For the given \(a\) with \(|a|\ne1\) take the family of characters
\[
  b\longmapsto\exp\!\left(\frac{\log|b|}{n\log|a|}\,\ell\right),
  \qquad b\in\mathbb C^\times .
\]
Since \(\log|bd|=\log|b|+\log|d|\), this is a continuous homomorphism
\(f:\mathbb C^\times\to T\). It kills \(B\) at every parameter, and
\(f(a)^n=\exp\ell=t^n\). Composing with the projection to the first
torus gives \(\phi\). Its values lie in the fixed part of the kernel of
the differential by the description of \(\operatorname{Ann}(B)\), and
\(\phi(a)^n=z^n\).
