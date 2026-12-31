# Mixed expansions at regular and central tuples

Use a finite family of distinct real places and a finite set of finite
places \(S\), with the choices of `Mixed.transferPair`. The radicand
is nonsquare at all selected places. For \(W\) in the finite coordinate
space, `mass` evaluates a finitely supported distribution on the finite
torus tuples over \(W\) against a pure product of torus tests.

The expression `expansion` on a mixed torus test \(y\) has two parts,
\[
 \sum_v b_v\,\mathrm{rows}(y,v)
   +\sum_k \mathrm{mass}(c_k,y_2)\,\mathrm{ev}(y_1,z_{\pi(k)}).
\]
Here \(v\) runs over regular rational rows in the support of \(b\).
The second sum allows several indices above the same real tuple.
For `orbitalExpansion` the real tuples are central in every component.
The analogous regular term uses `groupRows`. The singular term sums
products of real Jordan orbital integrals for the measures \(A\),
weighted by the distributions \(p_{j,e}\) evaluated on the transferred
finite product. The sign tuple \(e\) selects the Jordan orbit at each
real place. The finite tuples in these distributions need not be regular.

`ambientSource` applies the finite transfers before choosing an ambient
test and `ambientTarget` extends the finite torus product directly.
By `ambient_apply` the finite masses and regular rows take the same
values in these coordinates. The identities `expansion_eq_ambient`
and `orbitalExpansion_eq_ambient` therefore hold on all pure tests.
`regularAgreement_iff_ambient` pushes the coefficients along the two
maps. Precomposition of `torusExpansion_interpolates` gives
`expansion_interpolates`.

`CalibratedOrbits` fixes the signed Jordan coefficients at every finite
tuple by collecting the \(c_k\) over \(\pi\) and applying the real
transfer factors with the chosen orbital scales. Under that hypothesis,
`orbitalExpansion_eq_transfer` follows from
`Arithmetic.sourceExpansion_eq_transferred`. For nonempty real index
set, global nonsquare radicand and open \(W\),
`regularAgreement_iff_expansions` transports
`Arithmetic.regularAgreement_iff_expansions`. It characterizes regular
agreement of two finite sums by equality of the expansions for **every**
regular mass \(b\), holding the calibrated singular data fixed.
No inversion stability of \(W\) is required for this equivalence.
