# From local matching to the adelic class sum

`Global.Adelic.matching` proves
[`MatchingStatement`](AdelicTransferStatement.md). The identity is
Langlands and Shelstad, *On the definition of transfer factors* (1987),
§6.1, (6.1.4),
\[
 \Phi_{\mathbb A}^{\mathrm{st}}(\gamma_H,f^H)=
 \sum_{[\delta]}\Delta_{\mathbb A}(\gamma_H,\delta)
          \Phi_{\mathbb A}(\delta,f).
\]
Here \(\gamma_H\) is a strongly \(G\)-regular rational point in the
adelic image range. The source classes have adelic image \(\gamma_H\).
The stable integral on the left sums over the target classes everywhere
locally stably conjugate to \(\gamma_H\). The hypothesis on the local
rows \(q_v\) identifies them with the components of this rational point.
The proof makes explicit the product expansion between (6.1.3) and
(6.1.4) on pp. 43–44 of the retained text
`langlands-shelstad-1987-definition-transfer-factors`
(SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

The measures are parameters. `Classes.OrbitalProduct` assumes integrability
and the product formula for each individual orbit with the chosen quotient
measures. In the LS application these come from unnormalized Tamagawa
measures. The passage to sums over classes requires a separate argument.

## Expanding a product of class sums

`Classes.euler` applies to either group. Write \(s_v\) for the finite
local label set and \(i_v(y)\) for the label of an adelic class \(y\).
Suppose that
\[
 z(y)=\prod_v w_v(i_v(y))
\]
with convergence over the directed set of finite subsets of places.
`Classes.UnitSupport` provides an adelic class \(x\) and a finite set
\(T\) outside which \(w_v(j)=0\) whenever \(j\ne i_v(x)\). This set of
exceptions can depend on the orbital integrals and can differ from the
set \(S\) specifying the product tests.

* If two representatives have identical labels, their components are
  locally conjugate. `Classes.LocalGlobal` and uniqueness of representatives
  then identify them.
* Every tuple in \(\prod_{v\in T}s_v\) occurs with the labels of \(x\)
  on the complement. Choose the indicated local points at the changed
  places and retain the components of \(x\) elsewhere. The resulting
  family agrees almost everywhere with an adelic point, so
  `AdelicGroupPoints.glue` realizes it. The local membership criterion
  places this point in the specified locus. Passing to the chosen
  representative preserves each local class, giving an embedding \(E\)
  of the finite tuple space.
* A representative outside the image has a zero local factor off \(T\).
  Its convergent product is zero, giving finite support of \(z\).

For \(U\supseteq T\) finite, `Classes.expand` proves
\[
 \prod_{v\in U}\sum_{j\in s_v}w_v(j)=
 \sum_{a\in\prod_{v\in T}s_v}\prod_{v\in U}w_v(i_v(Ea)).
\]
On \(T\) this is finite distributivity (`Fintype.prod_sum`). On
\(U\setminus T\) the local sum reduces to the single term indexed
by \(i_v(x)\), a common factor for all tuples. Taking limits of the
finite sum proves convergence of the left side to \(\sum_y z(y)\).
The proof allows the common factors to vary with the place and to vanish.

## Applying the expansion

On \(S\) the transfer has the prescribed matching factors. Elsewhere
`PlaceMatching.FundamentalLemma` from
[`Global.PlaceMatching`](../Global/PlaceMatching.md) applies to the two
units. By `GoodOutside` the hyperspecial levels have volume one, so
the characteristic functions already equal the volume-normalized tests
of §6.1. `matchesAt_pure`
groups the infinite factors, and `matches_includeAt` gives the matching
of restricted tensors.

On the source side (6.1.2) and (6.1.3) enter through the finite product
hypothesis for `Global.deltaA` from [`Global`](Global.md). The finite
product is also a convergent product. Multiplication by the product
of ordinary orbital integrals gives the required \(z\) in `Classes.euler`
for (6.1.1). Compatibility identifies the local multiplier with
`LocalLocus.Factors.full` from
[`Global.LocalMatching`](../Global/LocalMatching.md). This is the
coefficient for normalized orbital integrals multiplied by the source
discriminant weight and divided by the target weight. Thus the ratio
occurs once, in the factor, and the orbital integrals are ordinary.
Multiplication preserves all the required zeros.

On the target side the expansion uses the ordinary integrals on the
local classes in the stable orbit. Evaluating the sum of linear maps
in `Measures.stableClassical` gives exactly the local sum in this
expansion. The classical matching equation at the row for \(\gamma_H\)
identifies the two products term by term. Uniqueness of their limits
proves the asserted global equality.
