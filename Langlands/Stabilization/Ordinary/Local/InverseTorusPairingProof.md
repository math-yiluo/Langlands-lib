# Proof of inversion in the Tate–Nakayama factors

`Langlands.Stabilization.Ordinary.Local.inverseTorusPairing` proves
[`InverseTorusPairingStatement`](InverseTorusPairing.md).

## The invariant class

Let $h,j\in G_{\rm sc}(K)$ witness two instances of `IsInvariantClass`.
Their images in $G(K)$ conjugate the same $\gamma_G$ to the same torus
point. Thus the image of $h j^{-1}$ centralizes that point. The
centralizer hypothesis supplies a $T(K)$-point with this image.
`scLift` uses the pullback square defining $T_{\rm sc}$ to give a
point $q\in T_{\rm sc}(K)$ mapping to $hj^{-1}$.

The projection to $G_{\rm sc}$ is a closed immersion by base change.
In particular `scInjective` gives injectivity on $K$-points.
`scEquivariant` gives equivariance by naturality of coefficient change.
We can therefore verify the coboundary identity in $G_{\rm sc}(K)$,
where it reads
$$
j\sigma(j)^{-1}
=(hj^{-1})^{-1}\,h\sigma(h)^{-1}\,\sigma(hj^{-1}).
$$
Hence the two locally constant cocycles represent the same class.
This proves the independence of the conjugating element used in
Langlands–Shelstad §3.4, p. 25.

## Values

`inverseValue` uses `LocalDuality.torusDuality`. Both the map from
fixed points to components and the map from components to characters
of $H^1$ preserve inversion. Evaluation gives the asserted equivalence
for `HasTorusValue`.

`invertDeltaWitness` keeps the invariant class and replaces the fixed
dual point by its inverse. Restriction along the cocharacter map
commutes with inversion, so the result is a witness for the inverse
factor at the inverse dual point. Applying this twice gives both
directions. The class is unique by the first part, the fixed point
is prescribed by restriction, and the pairing has a unique value by
`existsUnique_hasTorusValue`. This identifies the inverse of the
chosen value with the chosen value for the inverse point. If there
is no witness on one side then there is none on the other, so both
functions take the default value $1$.

## Hypotheses

The assumptions that $F$ is a nonarchimedean local field and that $K$
is a separable closure of $F$ enter only through
`LocalDuality.torusDuality`. That result is used by `inverseValue` for
a torus $T$, with the hypothesis `IsTorus`, and by
`existsUnique_hasTorusValue`. In the specialization the torus hypothesis
for $T_{\rm sc}$ is `AlgebraicFundamentalGroup.Choice.scPreimage_isTorus`.
The geometric centralizer hypothesis is used once, in `uniqueInvariant`,
to put the image of $hj^{-1}$ in the image of $T(K)$. The equivalence
for `IsDeltaIIIOneValue` at $s$ and $s^{-1}$ does not use it. The
equality for `deltaIIIOne` does use it, through the uniqueness of the
invariant class in `uniqueDeltaValue`.
