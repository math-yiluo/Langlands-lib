# Admissible replacement and independence over the identity

`admissibleUnipotentIndependence` proves
`AdmissibleUnipotentIndependenceStatement`: the restriction step of
Arthur, *A stable trace formula III. Proof of the main theorems*, §9,
pp. 130–131, at the identity translate when $S$ contains a finite place
$v$. The admissibility condition and the support condition on
distributions are those of *A stable trace formula I. General
expansions*, §1, pp. 15–17. The proof follows the route sketched in the
Markdown page of the statement module. It uses two results proved
elsewhere in the Library: `weylGeometry` (`WeylGeometryStatement`) and
`admissiblePolynomialCut` (`AdmissiblePolynomialCutStatement`).

## Weyl coefficients over the identity

`weylPolynomial_one` computes the shifted adjoint characteristic
polynomial at the identity. The adjoint action of $1$ is the identity,
so the shifted operator is zero, and the characteristic polynomial of
the zero endomorphism is $X^d$ with $d$ the dimension of the Lie
algebra. `identityDegree G w i` records this $d$ for the local component
$i$ at the place $w$, and `weylTuple_one` gives the Weyl tuple of a
point $\langle j,1\rangle$: at $w$ it is $X^{d}$ for the component
$j(w)$.

`weylTuple_of_identity` shows that every point $x$ of a class $c$ whose
semisimple class is an identity class has the Weyl tuple of some point
$\langle j',1\rangle$. The class $c$ is the orbit of a point
$\langle j,y\rangle$ in which $y = t u$ has semisimple part $t$, and the
identity class is the orbit of $\langle j',1\rangle$. Three facts give
the equality of Weyl tuples:

* `GlobalCentralTorus.weylTuple_of_mem_orbit` moves $x$ to
  $\langle j,y\rangle$;
* the Jordan part of `weylGeometry` replaces $y$ by its semisimple part
  $t$ at every place;
* $\langle j,t\rangle$ lies in the orbit of $\langle j',1\rangle$, by
  `GlobalCentralTorus.mem_orbit`, so `weylTuple_of_mem_orbit` applies
  again.

## The cut test

Fix a test $f$ and write $w$ for the place $v$ viewed in $S$. Let
$A$ be the set of polynomials $X^{d}$ with $d$ = `identityDegree` of a
local component at $v$. It is finite because there are finitely many
components (`MultipleGroup.finite`). After localization at $S$ it is
admissible: no member is zero, and the trailing coefficient of each
member is $1$, a unit at every place.

The image $C$ of the support of $f$ under the Weyl tuple has compact
coefficient bounds. For each degree $n$, the coefficient map is
continuous on the height domain and invariant under central translates,
by the regularity part of `weylGeometry`, so the compact set given by
`CompactModTorus` bounds the coefficients of $C$. The degrees at $w$ are
bounded by the largest `identityDegree`, since the characteristic
polynomial of an endomorphism has degree equal to the dimension.
`admissiblePolynomialCut` then supplies a clopen set $U$ of coefficient
sequences at $v$ that contains the sequences of all members of $A$ and
such that the points of $C$ whose coefficients at $v$ lie in $U$ form an
admissible set.

`WeylCutoffs` turns the indicator of $W_v^{-1}(U)$ times $f$ into a test
$g$. Since $U$ is clopen and $W_v$ is continuous, the closed support of
$g$ lies in the part of the support of $f$ where $W_v\in U$, and the
closed support of $f-g$ lies in the part where $W_v\notin U$. Hence:

* $g$ is admissible, as its Weyl tuples form a subset of the admissible
  set given by $U$.
* Each invariant basis vector of the part vanishes on $f-g$. By
  `DistributionBasis.supported` it vanishes on tests whose support
  avoids a union of classes with identity semisimple class modulo the
  centre. On these classes $W_v$ is the sequence of some $X^d$ in $A$,
  by `weylTuple_of_identity` and `weylTuple_one`, so it lies in $U$,
  while the support of $f-g$ avoids $W_v^{-1}(U)$.
* Under `StableFibreKernels`, stable nullity passes from $f$ to $g$.
  Each form $L$ of the family is supported on a single fibre
  $W_v^{-1}(a)$. If $a\in U$, the support of $f-g$ avoids the fibre, so
  $L(g)=L(f)=0$; otherwise the support of $g$ avoids it and $L(g)=0$.

## Independence

For a test $f$ and the function $g$ built above, evaluation at $f-g$,
the map $L\mapsto L(f-g)$, is a linear form on `D.U p`. It vanishes on
each basis vector `D.A p i` by the previous section, and `D.A p` is a
basis of `D.U p`, so it vanishes on all of `D.U p` (`Basis.ext`). By
linearity of each $L$, this gives $L(g)=L(f)$ for every $L$ in
`D.U p`; this is the replacement assertion.

For the first independence assertion, let $\Phi$ send $L$ in `D.U p` to
its values on `T.adm`. If $\Phi(L)=0$, then $L(f)=L(g)=0$ for every
test $f$, so $\Phi$ is injective, and it carries the linearly
independent family `D.A p` to a linearly independent family
(`LinearIndependent.map'`).

For the second, let $\Psi$ send $L$ to its values on
`T.adm ⊓ D.stablyNull`. The basis vectors of `D.B p` with indices
outside `D.Δ` are linearly independent. Their span meets the kernel of
$\Psi$ only in $0$. If $L$ lies in both, then $L$ vanishes on
`D.stablyNull`, because the replacement of a stably null test is
admissible and stably null. By `D.StableSpan`, $L$ lies in the span of
the stable basis vectors. The spans of the basis vectors with indices
in `D.Δ` and with indices outside it are disjoint
(`LinearIndependent.disjoint_span_image`), so $L=0$.
`LinearIndependent.map` then gives the independence of the images under
$\Psi$, which are the required evaluations.
