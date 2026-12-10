# Specializing coefficients to formal arcs

A map from the coefficient ring to \(B[[t]]\) sends a series in \(u\) to a
series in \(B[[t]][[u]]\). The latter ring is the ring of power series in
two variables. Substituting \(t\) for both variables gives the homomorphism
`specialize`. It sends a constant series to the specified image of its
coefficient and sends \(u\) to \(t\).

Taking the constant coefficient after specialization amounts to taking the
constant coefficient in both variables. This lets a polynomial identity
with formal arc parameters be specialized even when its base point varies
along the arc.
