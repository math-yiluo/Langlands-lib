# Proof of arithmetic support of the proper Levi remainder

For a fibre with a proper selection, apply `heckeBlocks` to the Levi data
of `ResidualInducing`. Rigidity identifies its parameter with $\psi$,
fixing the radius and giving $\psi=s+s^\vee+r$ on block multisets.
`ellipticSupport` and the ordinary inducing rule exclude ellipticity.
Expand $r$ and collect the GL part as $s+v$. This sum is nonempty since
$s$ has positive degree. Additivity of duality gives exactly `Source.Proper`
with the same fitting finite set. Take the contrapositive and use
`HeckeLevi.remainder_eq_zero` for the assertion about all level tests.
