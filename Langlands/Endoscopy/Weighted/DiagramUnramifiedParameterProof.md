# Proof of the shifted stable Lie parameter in an unramified diagram

`Langlands.Endoscopy.Weighted.diagramUnramifiedParameter` proves
[`DiagramUnramifiedParameterStatement`](DiagramUnramifiedParameter.md), which
relates the inverse in Waldspurger, *A propos du lemme fondamental pondéré
tordu*, §5.3, p. 151, (1), to the shift in the definition of \(\varphi\) in
§5.4, p. 152. The module first proves the conditional form
`diagramUnramifiedParameter_of`, which derives the statement from
[`DiagramUnramifiedSplittingStatement`](DiagramUnramifiedSplitting.md) and
[`DiagramShiftStabilityStatement`](DiagramShiftStability.md). It then applies this
to `diagramUnramifiedSplitting` from
`Langlands.Endoscopy.Weighted.DiagramUnramifiedSplittingProof` and
`diagramShiftStability` from `Langlands.Endoscopy.Weighted.DiagramShiftStabilityProof`.
The other inputs are the proved theorems
`diagramLieParameter` ([`DiagramLieParameterStatement`](DiagramLieParameter.md)),
`diagramToralTransport` ([`DiagramToralTransportStatement`](DiagramToralTransport.md)),
`diagramAmbientRegular` ([`DiagramAmbientRegularStatement`](DiagramAmbientRegular.md))
and `diagramLeviShift` ([`DiagramLeviShiftStatement`](DiagramLeviShift.md)).

Notation: \(K=F^{\mathrm{sep}}\) (`SeparableClosure F`). `A` is the alignment
`DiagramUnramifiedAlignment U S` and `R` the differential comparison. The
rational inclusion is \(f=\) `A.inclusion` \(=\) `A.right.hom ≫ Q.point.twist.i`,
\(N=\) `Q.point.twist.N`, and \(i=\) `U.target ≫ (𝔹).map Q.point.twist.i` is the
target torus chart in the original group. Write \(X(x,y)=\) `L.sourcePoint x y`.

## Auxiliary lemmas

The namespace `DiagramUnramifiedParameterProof` contains four lemmas.

- `isDiagramTorusTransport_comp`: an `IsDiagramTorusTransport g n i f e N y` into
  `M` gives one into `M'` along any homomorphism `j : M ⟶ M'`. The chart is
  `i ≫ (𝔹).map j`, the inclusion `f ≫ j`, the subgroup the image of \(N\) and the
  point the image of `y`. The square of the hypothesis is composed with
  `(𝔹).map j`. Then `innerIso_hom_comp` moves the inner automorphism past `j`, and
  `baseChangeCoeffEquiv_map` identifies the image of the conjugating point.
- `targetMapLinear_injective`: for an isomorphism `φ : M ≅ E` the differential
  `Lie.targetMapLinear φ.hom K` is injective. Applying the differential of
  `φ.inv` returns the vector, by `DiagramLeviCoverProof.targetMapLinear_comp` and
  because the differential of the identity is the identity.
- `exists_smul_iff`: let `φ : M ≅ E` be an isomorphism and \(Z_0\) a geometric
  vector of `E`. Let \(W\) be a nonempty set of geometric vectors of `M` such that
  the image under `φ` of each \(w\in W\) is \(a\cdot Z_0\) for some geometric
  point \(a\). Then for a rational vector \(Y\) of `M`, the extension of
  \(\varphi(Y)\) to \(K\) is geometrically conjugate to \(Z_0\) in `E` if and only
  if the extension of \(Y\) is conjugate in `M` to some \(w\in W\). The proof
  rewrites the extension of \(\varphi(Y)\) by
  `lieKernelMapLinear_targetMapLinear`. In one direction the conjugating point
  \(r\) of `E` gives \((a r)\varphi^{-1}\) in `M`, and injectivity of the
  differential of `φ` yields the identity in `M`. In the other direction a
  conjugating point \(r\) of `M` gives \(a^{-1}\,\varphi(r)\), by
  `lieKernelHomLinear_adjoint`.
- `isClosedSubgroup_of_isConnectedFixed`: let \(G\) be an affine group scheme
  locally of finite type over a field and \(\alpha\) an automorphism with
  \(\alpha^m=1\), \(m>0\). Then the neutral fixed group `i : D ⟶ G` of \(\alpha\)
  (`IsConnectedFixed α i`) is a closed subgroup. Write \(i=j\circ c\), where
  \(c\) represents the fixed subgroup of \(\alpha\) and \(j\) is an open
  immersion. Let the cyclic group \(\mathbb Z/m\) act on \(G\) through \(\alpha\).
  By `Geometry.Building.isFixedPointRepresentation_iff_endomorphismFixed`, \(c\)
  represents its fixed points. By
  `Geometry.Building.IsFixedPointRepresentation.isClosedSubgroup`, \(c\) is then a
  closed immersion. So the source of \(c\) is locally of finite type, and
  `isClosedImmersion_of_isOpenImmersion_of_field` makes the open immersion \(j\)
  closed, since an open subgroup over a field is closed. Hence \(i\) is a closed
  immersion. This follows the construction of the cyclic action in
  `isConnectedReductive_of_isConnectedFixed`.

## The conditional theorem

`diagramUnramifiedParameter_of` takes the two statements as hypotheses `hS` and
`hT`. Let `hLP` be `diagramLieParameter L` applied to the quasi-split hypothesis.
Let `hReal : U.Realizes R` be `hS` applied to `A.twist` and `A.projection`. This
gives maximality of both charts. It also gives, for every splitting `s z` and all
`x y`, two singletons: the torus image of \(X(x,y)\) under `U.source` is
`{sourceVector R x y}`, and the torus image under \(i\) of the second toral point
`diagramToralPoint g.datum K (diagramSecondCoordinates K L.C (s x, z y))` is
`{targetVector R x y}`.

- **Range.** `hrange` shows that the image of \(f\) on geometric points is \(N\).
  A point \(f(x)\) is the image of `A.right.hom x` under `Q.point.twist.i`.
  Conversely the image of \(x\) is \(f\) applied to `A.right.inv x`, because
  `A.right.inv ≫ A.inclusion = Q.point.twist.i`.
- **Closedness.** `D.redG.smooth` makes `D.G` locally of finite type, and
  `D.G` is affine. So `isClosedSubgroup_of_isConnectedFixed` applies to
  `Q.point.twist.neutral` with `Q.point.twist.pos` and `Q.point.twist.power`.
  `IsClosedSubgroup.iso_comp A.right` passes to \(f\).
- **Maximal torus, isogeny, splitting.** These are `hReal.2.1`, `hLP.1` and
  `hLP.2.1`.
- **Torus transport.** `isDiagramTorusTransport_comp` with
  `j = Q.point.twist.i`, applied to `A.second`, gives the transport into `D.G`.
  Its subgroup is the image of \(\top\) under the geometric points of
  `Q.point.twist.i`, which is \(N\) by definition, and its point is \(1\).
  The theorem records the transport with the range of \(f\) in place of \(N\)
  (`htransport`), using `hrange`, because that is the form `hT` takes.

### The class of `Y`

Fix `Y x y` and a splitting `s₀ z₀` from `hLP.2.1`. `diagramToralTransport` for
the chart `U.source` at the first coordinates of `(x, y)` gives a vector \(Z_0\)
spanning the torus image of \(X(x,y)\). By `hReal` this vector is
`sourceVector R x y`. Its second part, applied to `A.first`, gives three things:
the set \(W\) of torus images of \(X(x,y)\) in `m.group` is nonempty;
\(Y\in\mathrm{St}_m(X(x,y))\) if and only if the extension of \(Y\) is conjugate
to a vector of \(W\); and `A.left` carries every \(w\in W\) to a conjugate of
\(Z_0\). The base change of the identity equivalence of cocharacters is removed
by `simp`. `exists_smul_iff` with `φ = A.left` turns this into the first clause,
`A.Represents R Y x y ↔ Y ∈ stableToralClass m.pin (L.sourcePoint x y)`.

### Regular products

Assume `A.Represents R Y x y` and `RegularProduct R x y γB`. These give centralizer
roots for the character values of `Q.pair.e`, group regularity for those of
`γB`, and an exponential `exp` with `exp 0 = 1` and the product identity. For
each splitting `s z`, `diagramAmbientRegular L.T L.P L.C` gives three facts:
\(X(x,y)\) is regular, the barred toral point is regular, and every second
toral point `diagramSecondCoordinates K L.C (s x, (z y).1, w)` is regular. Here
`CharZero K` comes from the injective algebra map from \(F\). Regularity of
\(X(x,y)\) and the first clause put \(Y\) in a regular stable class. So
`hLP.2.2` gives the unique parameter. For each parameter `q` it also gives
`q.1.Nonempty` and `L.Realizes ψ Y q x y (s x) (z y).1 (z y).2` for every
isogeny `ψ` and splitting `s z`.

### Descent

Fix a parameter `q` and an isogeny `ψ`. For `s₀ z₀`, `L.Realizes` gives
`q.1 = stableToralClass h.pin (L.barredPoint (s₀ x) (z₀ y).1)` and that `q.2` is
central at `(z₀ y).2`. Then `diagramLeviShift S (s₀ x) (z₀ y).1 (z₀ y).2` gives
the unique `Z'` with `S.Transports q.2 Z'`. By `hReal`, `targetVector R x y` lies in
the torus image under \(i\) of each second toral point (`hmem`). For each `Z'` with
`S.Transports q.2 Z'`, `hT` is applied to \(i\), \(f\), `htransport`, the
coordinates `s₀ x, (z₀ y).1, (z₀ y).2`, this regularity, the nonempty class
`q.1`, the central vector `q.2` and the vector `targetVector R x y`. Two results
follow:

- The geometric orbit `S.geometricOrbit f q.1 Z'` is the orbit of
  `targetVector R x y` under the range of \(f\). `hrange` turns that range into
  \(N\).
- With `Z'` the transported vector, the Galois stability clause
  \(\sigma Z_0\in N\cdot Z_0\) holds for \(Z_0=\) `targetVector R x y`.

For an arbitrary splitting `s z`, `L.Realizes` for `s z` gives
`q.1 = stableToralClass h.pin (L.barredPoint (s x) (z y).1)` and centrality at
`(z y).2`. Then:

- `diagramAmbientRegular` gives regularity of the second toral point;
- `hmem` gives membership of \(Z_0\) in its torus image;
- `diagramLeviShift S (s x) (z y).1 (z y).2` gives the bijection
  `Set.BijOn (S.shift Z') (I.classOf q.1) (stableToralClass n.pin (S.point (s x) (z y).1 (z y).2))`;
- `hLP.2.2` gives `L.Realizes ψ' Y q x y (s x) (z y).1 (z y).2` for every isogeny
  `ψ'`.

These are the clauses of `A.Descent R Y x y q`.

The conditional theorem runs with `maxHeartbeats 1600000`. The proof is one
long tactic block over the whole diagram, and the default budget is exceeded
cumulatively, not by any single step.
