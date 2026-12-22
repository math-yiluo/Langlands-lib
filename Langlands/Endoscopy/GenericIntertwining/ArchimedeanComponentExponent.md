# Split characters of the special Levi constituents

AGIKMS §§1.2–1.3 twist inducing representations of the Levi. In the smooth induction model the coefficient lives on the zero Levi and the exponent is separate. The following derivation converts between these conventions one irreducible special Levi constituent at a time. In particular it does not require a single split character for the entire restriction from the orthogonal group.

`SplitAction π ξ` says that $\pi(\exp X)=e^{\xi(X)}I$ on the split part. For unitary irreducible $\pi$, `exists_splitAction` applies the unitary commutant theorem to each central $\exp X$. For any nonzero $v$ the scalar is the continuous function $\langle v,\pi(\exp X)v\rangle/\langle v,v\rangle$. The group law gives a character of the additive split space. The continuous exponential character theorem gives a real-linear complex exponent, and preservation of the norm of $v$ forces its real part to vanish.

`onZero` restricts to the zero Levi. The decomposition $m=m_0\exp X$ gives `SplitAction.action`. Since the split part acts by scalars, closed submodules invariant under the zero Levi are invariant under the whole Levi. Thus `SplitAction.irreducible` gives irreducibility on restriction. For the inducing subgroup, `SplitAction.inducing` gives the exact identity

$$
I(\pi|_{M_0},\nu+\xi)(s)x=e^{\nu(X)+\rho(X)}\pi(m)x,
\qquad m=\operatorname{levi}(s),\quad X=\operatorname{splitCoord}(m),
$$

where $I$ here denotes the inducing action, before passing to sections.

`zeroEquiv` identifies the zero group of the Levi with that of the zero Levi. `tempered_onZero` transports the measure along this equivalence. Compact elements of the Levi belong to its zero group and hence act through the maximal compact of the zero Levi. Finite compact orbit spans for the latter therefore suffice for the former. The coefficients on the two zero groups agree under the equivalence, giving all the required $L^p$ bounds.
