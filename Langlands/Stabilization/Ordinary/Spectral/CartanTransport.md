# Transport of smooth multipliers under affine parameter maps

Arthur, *A stable trace formula III*, §4, pp. 43–45, uses Weyl orbits of
infinitesimal characters and propagation of the strip of Lemma 4.1 through
proper transfers. This module treats the analytic change of variables for
an isometric identification of real multiplier spaces with a fixed shift
on the dual side. It gives sufficient conditions without identifying the
parameter map of any particular endoscopic datum.

Write $V',W'$ for the auxiliary space and its group, $V,W$ for the original
ones. `CartanTransport` specifies a linear isometry equivalence $e:V'\to V$
that carries each element of $W'$ to the action of some element of $W$.
The linear functional $s:V'\to\mathbb C$ is $W'$-invariant. For every
auxiliary label $\kappa$ suppose that for some $w\in W$,
$$ z_{p(\kappa)}(w e u) = z'_\kappa(u) + s(u) $$
for all $u$, where $p$ is the map of labels. By surjectivity of $w e$ and
the triangle inequality, `strip` sends a real-part bound $r$ to a bound
$\max(r,0)+\|\operatorname{Re} s\|$.

The pulled test is $u\mapsto \exp(s(u)) f(e u)$. It is smooth and
invariant for invariant smooth $f$ and has the same support radius bound.
`laplace_pull` changes variables by the volume-preserving map $w e$ in the
original transform. Invariance of $f$ removes $w$, leaving the transform
of the pulled test at $z'_\kappa$.
