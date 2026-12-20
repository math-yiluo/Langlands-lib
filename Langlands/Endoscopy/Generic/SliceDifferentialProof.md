# Proof of the two slice derivative formulas

`sliceDifferential` proves `SliceDifferentialStatement`. The calculation is
motivated by Varma, *On descent and the generic packet conjecture*, proof of
Proposition 4.8(a), §4.3, pp. 130–131. The first group variable is inverted
relative to Varma. In the source map the fiber coordinate contributes $z$ to
the first component in the fixed directions and $z-Lz$ to the second.

For a function taking zero to the group identity, record continuity at zero
and the strict derivative in the inverse chart. For the composite of the
chart with a continuous linear map the derivative is that map. For a product
the two derivatives add. To prove the latter assertion, compose the error term of
`ChartAddition` with the two coordinate functions, apply the strict chain
rule, and add back their sum. Continuity puts both group values in the chart
target near zero.

For $c(x,y)=(e(x,0),m b(y))$, the source and target at zero are $(1,m)$
and $(\iota(m),1)$ respectively. After left translation by $(1,m)^{-1}$,
the source map agrees locally with

$$
  (e(x,0)e(0,z),\ b(-Lz)b(y)b(z)).
$$

The target map, translated in the same way at its own center, agrees with

$$
  (e(Cx-x,0)e(0,y)e(x,0),\ b(z)).
$$

These identities follow by the assumed chart equivariances. Applying the
product rule and pairing the coordinate derivatives gives exactly the maps
of `sliceModulus` with $D=\mathrm{id}_T-L$.

$$
 A((x,y),z)=((x,z),y+z-Lz),\qquad B((x,y),z)=((Cx,y),z).
$$

The local product descriptions also give continuity at zero, as required by
`LeftDerivative`. The linear calculation supplies invertibility and gives
$\Delta(A)=1$ and $\Delta(B)=\Delta(C)$, hence
$\Delta(C)\Delta(A)=\Delta(B)$.
