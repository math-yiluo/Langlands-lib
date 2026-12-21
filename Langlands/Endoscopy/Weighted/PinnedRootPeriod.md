# Periods and units for signed root data

For Waldspurger §2.7 and the normalization in §5.4, the signed data on a
matching torus have two useful properties. The leading term only sees
the product of the orbit multiplier and the Lie denominator. Checking
that the Lie denominator itself is a unit requires control of the
multiplier.

`DiagramTorusMaps.latticePeriod` is the order of the twist as an
endomorphism of the ambient cocharacter lattice. The given exponent
of the torus quotient proves finiteness. Evaluating the rank constraint
of `WaldspurgerBound` at the residue characteristic $p$ gives
$\operatorname{rank} Y < \varphi(p)$, since otherwise $pe+1<p$ for a
positive integer $e$. The cyclotomic estimate `coprime_orderOf_lattice`
therefore makes the lattice period prime to $p$. Injectivity and
equivariance of the coroot map show that each root orbit length divides
this period. The scale divides the length even in the case where one
halves it. Hence `scale_norm_of_bound` gives norm one in each root field.
The presentation exponent may be any positive period.

`PinnedLieTarget.signed_constants` uses an unramified matching torus,
the spectral norm on its splitting field, odd residue characteristic
and a semisimple shift of prime-to-$p$ order. Inertia cannot reverse a
root, so the chosen characters are trivial on units. The signed
denominators are units, as are their adjustments by two. In the leading
term the orbit scale cancels with the inverse scale built into the Lie
denominator. Thus the leading constant is one and the type 3 correction
is one. `signed_corrected_of_split` applies this calculation to the
corrected explicit product and obtains the Lie product.

`signed_units_of_bound` further deduces the full unit conditions,
including the Lie denominators, from the bound on the ambient lattice.
These statements concern the explicit root component of the transfer
factor.
