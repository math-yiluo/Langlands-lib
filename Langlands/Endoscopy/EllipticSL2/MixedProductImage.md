# Image of mixed elliptic transfer on finite sums

Take a finite nonempty family of distinct real places of a number
field \(K\) and a finite set \(S\) of finite places, possibly empty.
Assume \(d\) is nonsquare over \(K\) and at all these places. Use
the independent character, scale and measure choices of
`Mixed.transferPair`. The existence results assume that both group
and torus measures are Haar at each place.

`Mixed.value` evaluates a finite formal complex linear combination of
products of torus tests on the full local product. Its arguments are a
tuple \(w\) of finite torus points and a tuple \(z\) of real torus points.
`rows` restricts each product to regular rational points whose finite
coordinates lie in \(W\). At those points `groupRows` multiplies the
finite-place transfer values and the real regular orbital expression.
`groupRows_eq` follows from `testTransfer_regular` at the real places.
`RegularAgreement` compares these group and torus expressions for
independent finite sums.

For **any open** \(W\), `rows_eq_iff` determines equality of the
evaluations for all \(w\) over \(W\) and all \(z\), even at tuples
with singular components. The proof combines `finiteValue_continuous`
and `interpolate_local` with `interpolate_factor`, then applies
interpolation to the two finite sums. Restriction proves the converse.
`regularAgreement_iff_value` applies this criterion after pushing the
source coefficients along `transferPair`.

`StableWindow` requires that the finite tuples over \(W\) are closed
under independent coordinate inversions. It holds for the full space.
For such an open window `exists_regularAgreement_iff` characterizes
the image by `Invariant`, the equality
\[
   Q(w^e,z^b)=Q(w,z)
\]
for every \(w\) over \(W\), every \(z\), and every choice of coordinates
\(e,b\) to invert. This condition is on the value of the whole sum.

For necessity, `value_transfer_inv` uses `finiteValue_transfer` and
`testTransfer_inv` on each summand. Stability ensures that both
tuples belong to the region where agreement determines the values.
For sufficiency, `exists_averagedSource` chooses the preimages from
`Mixed.exists_evenSource` and expands both `finiteValue_even` and
`ev_evenPart`. Commuting finite sums gives the average of \(Q\)
over all pairs of inversion choices. The weights sum to one in each
factor, so the average agrees with an invariant \(Q\) on the region.
`exists_uniformSource` uses the same map on pure tests for every
sum and every stable open window. Each selected pure source preserves
the regular stable elliptic integrals of a fixed finite test family.
This last assertion concerns the pure preimages individually.
