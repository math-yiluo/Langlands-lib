# Proof of stable transfer for twist-invariant packet vectors

The theorem `mixedStableFixed` proves `MixedStableFixedStatement`, the linear
algebra reduction for the Jacquet comparisons in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 132–137.
Fix tests `A : MixedStable.Tests B F J` and write $\tau$ for the simultaneous
determinant twist `change A.δ` of the labels `TableIrr B`. The proof builds the
subspace and the map as the graph of a relation between ordinary and twisted
vectors. Every auxiliary declaration below lives in the namespace
`MixedStable.Fixed` and is private to the module.

## The graph relation (`Graph`)

An ordinary vector $v$ is paired with a twisted vector $w$ when

- $v$ vanishes at labels whose group is outside `A.scope`,
- $v$ is fixed by $\tau$, that is, `v.mapDomain τ = v`,
- $w$ lies in `A.grades`, and
- for every test index $j$ the ordinary evaluation
  `ordinary B (A.group j) (A.test j) v` equals the twisted value `A.right j w`.

The ordinary vectors admitting such a partner form the submodule `space`: each
condition is preserved by sums and scalar multiples, the partner of a sum being
the sum of the partners.

## Lowering (`lower`)

If $v$ is paired with $w$, then `complexEnd F v` is paired with $J w$.

- **Support.** By `A.closed`, a nonzero entry of `F` at a pair of labels whose
  source group is allowed has an allowed target group. Expanding $v$ in the basis
  of its support (`expand`) shows that `complexEnd F v` vanishes outside the
  allowed groups.
- **Invariance.** Since $\tau$ is an involution (`twice`) and the matrix of `F` is
  invariant under simultaneous twist of both indices (`A.comm`), `complexEnd F`
  commutes with `mapDomain τ` (`twist`). So `complexEnd F v` is again fixed by $\tau$.
- **Grades.** `A.lower` gives $J w \in$ `A.grades`.
- **Test values.** For a test index $j$, apply the descent hypothesis
  `A.descent j` to the finite support of $v$ and the singleton $\{w\}$. It yields
  indices $q_l$ and coefficients $c_l$ with
  `ordinary B (A.group j) (A.test j) (complexEnd F (single p 1))` equal to
  $\sum_l c_l$ `ordinary B (A.group (q l)) (A.test (q l)) (single p 1)` for every
  allowed $p$ in the support, and `A.right j (J w)` equal to
  $\sum_l c_l$ `A.right (q l) w`. Expanding $v$ in its basis, using that its
  support consists of allowed labels, and exchanging the two finite sums turns the
  first identity into
  `ordinary … (complexEnd F v)` $= \sum_l c_l$ `ordinary … (q l) v`. The pairing of
  $v$ with $w$ identifies the right side with $\sum_l c_l$ `A.right (q l) w`,
  which is `A.right j (J w)`.

Hence `space` is invariant under `complexEnd F`.

## The zero partner forces the zero vector (`detects`)

Suppose $v$ is paired with $0$. At a label outside the allowed groups $v$ vanishes
by the support condition. At an allowed group $H$, let $u$ be the restriction of
$v$ to the fiber `tableFiber B H`. Invariance under $\tau$ gives invariance of $u$
under the label twist `(A.δ H).twist`.

- **Connected tests.** For a connected test $k$ at $H$, coverage (`A.cover`)
  supplies an index $j$ with the same ordinary evaluation, so
  `ordinary B H k v = A.right j 0 = 0`. This value is the realized character
  `B.S.realize H u k` multiplied by the inverse of the component index
  `(B.C.kind H).index`, which is nonzero. Hence the realization of $u$ vanishes
  on every connected test.
- **The other component.** Split an arbitrary test $f$ at $H$ into a test $f_0$
  supported on the identity component and a test $f_1$ on the other component
  (`ComponentTests.split` from `A.split H`). By `DetTwist.realize_twist`, twisting
  the labels multiplies the realization on $f_1$ by the parity character at $1$,
  which is $-1$. As $u$ is twist invariant, its value on $f_1$ equals its own
  negative, hence is zero.
- **Conclusion.** `realize_add_test` writes the value on $f$ as the sum of the
  values on $f_0$ and $f_1$, both zero. Linear independence of the characters at
  $H$ (`A.independent`) makes the realization injective (`realize_injective`), so
  $u = 0$.

Therefore $v = 0$.

## The map (`unique`, `construct`)

Totality of the twisted tests (`A.total`) shows that the partner of an ordinary
vector in `space` is unique: two partners in `A.grades` with the same values
differ by an element of `A.grades` killed by every `A.right j`. Choosing the
partner of each element of `space` defines a map $M$. Uniqueness makes $M$
additive and homogeneous, and $M v = w$ whenever $v$ is paired with $w$.

- **Injectivity.** If $M x = M y$, then the partner of $x - y$ has the same test
  values as $0$, so it is $0$ by totality; `detects` then gives $x = y$.
- **Equivariance.** `lower` pairs `complexEnd F v` with $J(M v)$, so by uniqueness
  $M$ sends the restriction of `complexEnd F` to `space` to $J$ composed with $M$.

## Endpoints (`endpoint`, `atKey`, `outside`)

Let `T : FixedEndpoint A D x w` and let $P$ be the unsigned packet vector
`packet (tableFiber B (B.P x).group) (B.packet x)`, the sum of the basis vectors
of the packet labels at the group $G_x$ of the key $x$. Then $P$ is paired with $w$.

- **Support.** $P$ vanishes outside $G_x$ (`outside`), and $G_x$ is allowed by
  `T.allowed`.
- **Invariance and grades.** These are `T.fixed` and `T.inside`.
- **Test values at $G_x$.** For an index $j$ with `A.group j` equal to $G_x$,
  `T.source` supplies a function $f$ matched under the principal relation with the
  test and with `A.right j w` equal to `(D.L x).extendedTheta f`. The restriction of
  $P$ to the fiber is the packet vector at the trivial class (`project_packet`).
  Since the Arthur component is trivial (`T.arthur`), `atKey` identifies the
  ordinary evaluation of $P$ with `B.S.connectedValue (B.P x) (B.packet x)` on the
  test: both are the inverse component index times the sum of the packet
  characters. The first endoscopic character relation `T.ecr` equates this value
  with `(D.L x).extendedTheta f`.
- **Test values at other groups.** The restriction of $P$ to any other fiber is
  zero, so the ordinary evaluation is zero, and `T.outside` gives
  `A.right j w = 0`.

So $P$ lies in `space` and, by the characterization of $M$, is sent to $w$. The
theorem `mixedStableFixed` assembles `construct` and `endpoint`.
