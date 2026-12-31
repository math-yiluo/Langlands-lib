# Components in regular Levi induction

Let $m:M\to G$ be a global Levi embedding and let $V$ contain the
archimedean places. Take regular stable classes $\delta$ and $\varepsilon$
for the two central characters. Suppose that an injection $\varphi$ of
their ordinary orbit sets carries each orbit to one containing the image
of **every** lift. Write $C_v(\delta)$ for the set of component indices
of local points occurring at $v$ in $\delta$, and similarly for
$\varepsilon$. Write $n_v$ for the number of distinct ordinary projections
of a class at $v$. Several projections may have the same component.

`LeviComponentCoverageStatement` gives two criteria.

* For any lift $y$ of an ordinary orbit $d$ in $\varepsilon$, one has
  $d\in\operatorname{im}\varphi$ if and only if the index of $y_v$ lies
  in $m_v(C_v(\delta))$ for every $v\in V$.
* At any single $v\in V$, one has $n_v(\delta)=n_v(\varepsilon)$ if and
  only if $C_v(\varepsilon)\subseteq m_v(C_v(\delta))$.

The hypotheses include `LeviCosetDescentStatement`,
`LeviRegularConjugacyStatement`, `LeviRegularCoverageStatement` and
`LeviOrbitFactorsStatement`. The component condition uses only indices
represented by the stable classes, with central translations allowed in
the ordinary projections. This is a derived geometric criterion for
comparing the terms of the finite sums in Arthur, *A stable trace formula I.
General expansions*, §1, (1.6)–(1.7), pp. 16–22. It leaves both the
component inclusion and the comparison of measures to be established
in an application.
