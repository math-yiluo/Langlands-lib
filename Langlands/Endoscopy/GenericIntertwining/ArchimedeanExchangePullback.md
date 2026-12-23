# Transporting the two summands of the inducing representation

This is a consequence of the pullback prescription in AGIKMS
(arXiv:2410.13504v3, §1.7) and the index two restriction of the full
orthogonal inducing representation. Work with a `WeylReflection` on
stable pairs and assume that its special representative $u$ carries
the source split part onto the target one. Use the full representative
$i(u)$ for sign zero and $i(u)\epsilon$ for sign one.

`pullSpecial` is inverse conjugation on the special Levis, followed in
the second case by the reflection. `pull_inc` identifies it with the
restriction of `pullLevi`. For any constituent $V$ of the source
restriction, `pull_constituent` proves that the same subspace is an
irreducible constituent of the transported restriction. Invariance in
one direction uses `pull_inc` and in the other uses surjectivity of
`pullSpecial`. Suppose $\pi(\epsilon)V=V^\perp$. The pullback of the
target reflection is the source reflection times an element of the
special Levi, by `pull_epsilon` and conjugation by $\epsilon$. The
special element maps $V$ onto itself using also its inverse. Thus the
target reflection still exchanges the summands (`pull_exchange`).

`pullParameter` uses the inverse adjoint action in the order prescribed
by the sign. Applying `pull_inc` to exponentials and using the
conjugation identities of the Weyl and reflection maps proves `pull_exp`
and `pull_split`. In particular the exponent of the transported
summand may involve the extra reflection. `parameter_unique` uses
injectivity of the split exponential to see that two transports by the
same reflection give the same dual map. `pull_invariant` now gives
invariance of the transported twist if the original twist is invariant.
The zero-Levi actions on the transported summand agree with the special
pullbacks for the two signs by restriction of the full coefficient
identities (`part_zero`, `part_zero_outer`).
