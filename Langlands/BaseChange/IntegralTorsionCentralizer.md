# Integral coordinates on centralizers of local torsion matrices

`Langlands.BaseChange.IntegralTorsionCentralizer K r` concerns an integral
invertible matrix $T$ of size $r$ over a characteristic-zero nonarchimedean
local field $K$. Suppose $T^m=1$ and $m$ is a unit in the integer ring of $K$.
Then there are finitely many finite local extensions $L_i/K$ with compatible
valuations, positive integers $d_i$ and a tuple $x$ generating $\prod_i L_i$
as a $K$-algebra, with $x^m=1$. There are simultaneous isomorphisms

$$
e:K^r\simeq\prod_i L_i^{d_i},\qquad
f:Z_{\mathrm{GL}_r(K)}(T)\simeq\prod_i\mathrm{GL}_{d_i}(L_i).
$$

The first is linear, carries the standard lattice onto the product lattice and
turns $T$ into multiplication by $x$. The second is a topological group
isomorphism. It describes the action in the same coordinates and takes the
intersection with the integral subgroup exactly onto the product of the
integral subgroups.

This is a derived coordinate lemma for the restriction to centralizers in
Kazhdan and Patterson, *Towards a generalized Shimura correspondence*, proof
of Theorem 5.2, p. 212. The proof `integralTorsionCentralizer` combines
`integralTorsionCoordinates` with `scalarCoordinateCentralizer`. Equip the
extensions with the spectral norm and valuation to obtain the module topology
and identify the integer rings. Passing to units by
`glCentralizerMatrixProductEquiv` preserves the action formula. A matrix has
integral entries exactly when it preserves the standard lattice, as testing
on standard basis vectors shows. Pulling back vectors supported in one factor
proves the forward direction of this criterion in product coordinates. The
reverse direction follows by applying each integral matrix to its component.
Apply the criterion to the group element and its inverse.
