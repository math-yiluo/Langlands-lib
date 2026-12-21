# Central characters and transfer on orbital quotients

Mœglin–Waldspurger, vol. II, X.5.4, pp. 1208–1209, recall the transfer
factor identity for the fiber product of centers. This formulation isolates
its consequences for spectral transfer and for the stable central summands
of a finite length character. It applies equally with a Levi as ambient group.

Write $p:Z_1\to Z'$ for the surjection from the auxiliary center and
$r:Z\to Z'$ for the map from the ambient center, on local points.
`centralPairs` is their fiber product. A character $\lambda$ on this group
and the auxiliary central character $\chi$ agree on the kernel of projection
to $Z$. The statement gives a unique character $\mu$ of $Z$ satisfying
$$
\mu(z)=\lambda(z_1,z)^{-1}\chi(z_1) \qquad(p(z_1)=r(z)).
$$
The character identity is algebraic. No topological conclusion is included.

The ambient and stable orbital quotients are `A.Q` and `B.Q` of
`Endoscopy.SimultaneousTransfer`. Transfer $T$ on tests is specified by its
matching rows, and the selected stable evaluations must separate stable
classes. For translations $Lf(x)=f(z^{-1}x)$ and $Rg(y)=g(z_1^{-1}y)$,
`CentralRow` records the following inputs on the quotients.

* Translation permutes the regular stable indices and transports the
  ambient representatives. The translated evaluations on translated tests
  give the old values.
* The translated row can be computed with those representatives. This allows
  the original matching matrix to have made other choices in that row.
* Each coefficient in the transported list picks up $\lambda(z_1,z)^{-1}$,
  the factor law recalled in X.5.4 with the other normalizations unchanged.

For every stable linear form $\pi$ with character $\chi$ under $R$, the
spectral transfer $\pi\circ T$ has character $\mu$ under $L$. The factor
law, the orbital translation formulas and existence of test transfer are
inputs. The statement is conditional on them for each central pair.

The second assertion starts with a finite sum of forms on the auxiliary
tests indexed by their distinct central characters, after grouping equal
characters. Suppose central translation preserves the kernel of stable
orbital integrals. The sum is stable exactly when each central summand
is stable. This concerns characters as linear forms, and requires no choice
of a decomposition of their underlying modules.
