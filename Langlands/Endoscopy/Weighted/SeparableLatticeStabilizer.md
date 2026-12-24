# The Lie lattice stabilizer over a separable closure

Let $F$ be a nonarchimedean local field, $K$ its separable closure, and
$O$ the valuation ring `sepClosureIntegers F`. Fix an affine group scheme $G$
over $K$ and an integral model $M$ of $G$ over $O$.

`HasReductiveDescent F M` asks for a reductive group scheme $G_0$ over the
integers of $F$ with an isomorphism from its base change to $O$ onto the
integral group of $M$. The ring map is the one coming from extension of the
valuation of $F$. The identification of the generic fibre of $M$ with $G$
is allowed to be defined over $K$ alone. For instance one can transport that
identification by an inner automorphism over $K$.

Under this descent hypothesis, `SeparableLatticeStabilizerStatement` says
that $s\in G(K)$ belongs to `M.integralPoints` if and only if

* for every $K$-character of $G$ its value at $s$ belongs to $O$, and
* $\operatorname{Ad}(s)X$ belongs to `M.lieLattice` exactly when $X$ does,
  for every vector $X$ of the generic Lie algebra.

Applying the first condition also to the inverse character forces every
character value to be a unit of $O$.

## Origin

This is the analogue over the separable closure of
`RationalLie.mem_integralPoints_iff` in `LatticeStabilizerIntegral`. The
intended reduction uses that a point of a finite type group over $F$ with
values in $K$ is defined over a finite extension. One can therefore test
integrality over a local field after identifying the model by descent. The
Lie lattice must also be compared under this extension of scalars. The
character and Lie conditions are the intrinsic form of the two tests in
`Facet.Chart.OriginModel.mem_integralPoints` before writing the Lie lattice
in chart coordinates. This module states the criterion and gives no proof.
