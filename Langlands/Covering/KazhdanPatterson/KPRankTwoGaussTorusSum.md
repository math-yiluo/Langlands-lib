# Rational torus summation of the Whittaker tensor

The rank-two calculation of Kazhdan and Patterson (*Metaplectic forms*,
§II.3, pp. 129–134) uses an Eisenstein section obtained from a restricted
tensor by rational torus summation. `gaussWhittakerTorusSum` is this sum at
cover parameter zero, indexed by rational diagonal matrices modulo the
rational power-center torus.

`gaussWhittakerTorusSum_locallyFinite` bounds the supporting rational classes
uniformly on a neighborhood of each adelic point. Outside a finite set of
places, the projection of the variable adelic factor is integral. If the
spherical factor over the product with a rational diagonal is nonzero, its
projection lies in the product of the local inducing torus and the integral
level. Comparing the valuations of the two diagonal entries shows that each
rational entry has valuation divisible by \(n\) there. The two entries and
their ratios therefore lie in the corresponding power Selmer group. The
Selmer finiteness theorem bounds the rational classes in the sum.

`gaussWhittakerTorusSum_mem_kpEisensteinSections` applies the induced section
construction to this locally finite sum. It uses the character extension on
the adelic inducing torus and the commutation of rational diagonal lifts with
the adelic power center.
