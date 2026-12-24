# Cancellation of the symmetric character products

Mœglin–Waldspurger I.2, pp. 30–31, use the induced character data in
the endoscopic cochain. `weilCochain` records both cochains in the same
dual torus, with the respective coroot multiplicities from
`DiagramWeilProduct`. This calculation for I.6.3(13) uses trivial
asymmetric characters. On a symmetric orbit the input gives a scalar for
each embedding, representing the induced character value there. The
product `symmetricRow` applies the cocharacters on the positive half of
the orbit. Each row product is then raised to its specified multiplicity.
The argument works pointwise and does not require a cocycle law for these
scalars.

For a cycle in the dual complex, `power_support` shows that the ambient
power exceeds the endoscopic one by one on the support. Indeed, there the
dual norm is $-1$, so the two powers are $1,0$ on ordinary rows and
$2,1$ on multipliable rows. Off the support, either the character product
is trivial by asymmetry or the dual norm is $1$ and the powers agree.
Thus `symmetric_quotient` restricts the quotient to the support and
identifies the remaining product with `rootProduct` for the restricted
parameters. `weil_quotient` retains also the quotient of the two
asymmetric sign products. Construction of the input parameters from
characters is independent of this cancellation.
