# Integrals when a lift carries the parabolic

This module treats the case of the Weyl integral in `ArchimedeanWeyl`
where the translated radical contributes no integration variables. It
derives the product and inverse directly from the covariance of the smooth
sections in `ArchimedeanModels`.

## The quotient and its integral

For a lift \(w:P\to Q\) satisfying `w.Carries`, the representative
\(\dot w\) conjugates the target radical back into the source radical.
Thus any two elements of the target radical have the same class in
`w.domain`, as proved in `subsingleton_domain`. With any probability
measure on this quotient, `realizes_left` evaluates the integral on a
smooth section \(F\) at \(g\) as \(F(g\dot w)\). The kernel is constant
and one may use the identity representative. The scalar majorant is
also constant on the quotient for each parameter. Consequently
`eq_left_of_fromIntegral` identifies an arbitrary continued integral
on its regular domain with this translation on **all** smooth inputs.

For a compact representative, `inPicture_left` commutes translation
with the flat transports and cancels the two changes of parameter.
The resulting constant picture gives the family `leftFamily` on the
entire split dual. It satisfies `FromIntegral` with the mass-one
measure, and `regularAt_leftFamily` supplies its smooth values at every
parameter for unitary inducing data.

## Representatives and inverse

The identity lift acts as the identity by `left_unitLift`. For lifts
carrying the successive parabolics and product data with
\(\dot w=\dot b\dot a z\), `Product.join_left` proves the corrected
composition formula. At \(g\) the correction acts on
\(F(g\dot b\dot a)\) by \(\sigma(z^{-1})\), which gives \(F(g\dot w)\)
by zero-Levi covariance. No centrality of \(z\) is needed.

`inverseLift` inverts the representative and both Levi identifications.
Given the reverse radical inclusion, `carries_inverseLift` obtains the
reverse carrying condition. `inverseProduct` takes the identity section
on the first singleton quotient and an arbitrary quotient section on
the second. With both carrying conditions, `undoLeft` is translation
back followed by the identification of the twice transported data.
The corrected product gives `undoLeft_left`. Evaluation at \(g\dot w\)
then gives `left_undoLeft`. For compact representatives and unitary
inducing data `continuous_undoLeft` uses compact evaluation to prove
continuity for the smooth topologies. These inverse identities concern
parabolic transports and do not treat cancellation of a pair of
nontrivial rank-one integrals.
