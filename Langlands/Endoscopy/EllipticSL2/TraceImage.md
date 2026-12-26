# Simultaneous elliptic transfer with repeated quadratic presentations

For the elliptic SL₂ tori of T. Kaletha, *Lectures on the Stable Trace
Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75, the results below
derive the simultaneous image from the single real transfer theorem,
the finite p-adic transfer theorem and `TraceCompatibility`. They allow
an arbitrary index type, including repeated presentations of a torus.

Fix a Haar measure on SL₂ and a reference group test $f_0$. At each
index $i$, choose a nonsquare $d_i$, a torus Haar measure of volume $V_i$,
an additive character parameter, a pinning parameter $t_i$, and a torus
test $g_i$. Use `realLambda` for the real parameter and `padicLambda`
for the p-adic additive character, denoting the resulting scalar by
$L_i$. Write $\kappa_i$ for the quadratic norm character.

`exists_realTransfers_iff_traceCompatible` and
`exists_padicTransfers_iff_traceCompatible` give a necessary and
sufficient condition for one group test to realize all $g_i$ while
preserving the regular elliptic stable integrals and regular split orbital
integrals of $f_0$. The normalized values
$$
  \frac{V_i}{\kappa_i(t_i)L_i}\,g_i(z)
$$
must agree on all regular points of equal trace, including pairs within
one presentation. The conclusion uses `AllRealTransfers` or
`AllPadicTransfers`, so it includes ordinary transfer, the genuine lifts
and the auxiliary comparisons for all compatible regular measures and
parameter choices satisfying the stated character equality. The test
spaces are `RealSheets` smooth tests over the reals and Schwartz–Bruhat
functions over a p-adic field.

Necessity follows by applying `traceCompatible_of_regularTransfer` to
the regular formulas. For sufficiency, compatibility gives inversion
invariance. Over the reals any two nonsquares are negative, so a single
index suffices if the family is nonempty. For an empty family take
$f_0$. Over a p-adic field the quotient of the multiplicative group by
squares is finite by `finite_quotient_range_powMonoidHom`. Select an
index over each class in the image of `ellipticSquareClass` and apply
`exists_padicTransfers_fixed_regular_iff` to these representatives.
In both cases the prescribed family and the family produced by this
one group test agree by `TraceCompatible.eq_of_representatives`.
