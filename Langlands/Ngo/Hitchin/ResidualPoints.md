# Test objects of the residual quotient

Let $G$ be flat and locally of finite presentation over $S$, acting on $Z$.
For every scheme $X$ over $S$, `QuotientObject.orbitAt` sends a point
$x:X\to Z$ to the trivial left torsor with its orbit map, in the fibre of
the fppf quotient over $X$. The construction uses the equivalence of points
over $S$ with sections after base change to $X$.

* `orbitAtHom` identifies an arrow to any pair $B$ with a section of its
  torsor whose image in $Z$ is $x$. This follows by evaluating at the unit
  using `orbitHomEquiv` and then taking adjoints.
* For a second orbit object at $y$, `orbitAtArrows` identifies the arrows
  with $k\in G(X)$ satisfying $kx=y$. The section in the target is $k^{-1}$,
  since equivariant maps of trivial left torsors use right translation.
  The proof uses equivariance of `Descent.output` to check its image.
* For $a:Y\to X$, the pullback of the unit section has image $x\circ a$
  by `Descent.value_pull`. This gives `pullOrbitAt` by the first bijection.
* `orbitAt_cover` uses `geometric_section` to obtain such a section for any
  pair over the spectrum of an algebraically closed field. This is the only
  coverage assertion here.

For the remaining action in the proof of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Proposition 4.15.1, p. 85, take the scheme data of
`ResidualProduct`. Assume its product group is flat and locally of finite
presentation. In the notation of that module `point` gives the object of
$(y,z)$, and `pointArrows` identifies its arrows to the object of $(y',z')$
with the pairs $(d,m)$ satisfying
$$
 d\cdot y=y',\qquad i(m)z=z'g(d).
$$
This follows by composing `labelsEquiv` with `orbitAtArrows`. `pullPoint`
and `point_cover` follow by pairing and projecting the two coordinates.
These formulas are conditional on the residual scheme presentation. They
do not identify the original reduced local factors with its input schemes.
