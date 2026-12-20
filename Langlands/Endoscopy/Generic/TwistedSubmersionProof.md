# Proof of the twisted pushforward criterion

`twistedSubmersion` proves `TwistedSubmersionStatement` by constructing a
pushforward on the product space and then applying it to tensor tests.
The argument works first with a continuous map $p$
constant on the orbits of a right action. Write $\alpha$ for the source
measure. Use the submodule of tests $f$ which are integrable on each fiber
and admit a target test $q$ vanishing off $p(D)$ with

$$q(p(x))=\delta^{-1}\int_H f(x\cdot h)\,d\nu(h)\quad(x\in D),\qquad
  \int q\,d\mu=\int f\,d\alpha.$$

For $f=1_W$ on one piece, take $q=\delta^{-1}\nu(J)1_{p(W)}$. This is a test
since $p(W)$ is open and compact. If $p(x)\in p(W)$, choose $y\in W$ and
$j\in H$ with $x=y\cdot j$. Then $1_W(x\cdot h)=1_J(jh)$, giving the fiber
formula by left invariance. On other fibers the integrand vanishes. The
volume equality $\nu(J)\mu(p(W))=\delta\alpha(W)$ gives equality of the
two masses because $\delta>0$.

Adding over the disjoint pieces handles indicators of compact clopen subsets
of $D$. The nonzero level sets of a test supported in $D$ give a second
finite decomposition, so all such tests belong to the submodule. Cut an
arbitrary source test down to the clopen set $D$. This leaves the fiber
integrals unchanged for $x\in D$ since $D$ is stable under the action.
The two pointwise
conditions determine its target test uniquely and imply linearity. Applying
the mass equality after multiplication by $k\circ p$ proves the adjoint
identity because the extra factor is constant on every fiber.

For twisted conjugation the homomorphism laws and the fixed image of
$\iota$ give invariance of $p$. Apply the linear map to the tensor $u\otimes b$
to obtain the bilinear map $P$. With $\alpha=\mu\otimes\nu$ and $D=G\times V$,
Fubini gives `IsTwistedPush` from the adjoint identity. The fiber formula becomes

$$P(u,b)(g\iota(m)\theta(g)^{-1})=
  \delta^{-1}\int_H u(g\iota(j))b(j^{-1}mj)\,d\nu(j)\qquad(m\in V).$$

If $P(u,b)(y)\ne 0$, then $y\in p(D)$ and some integrand on that fiber is
nonzero. This supplies both nonzero factors at a point of $D$ mapping to $y$,
as required by the support assertion of `TwistedFibers`.
