# Coefficient comparison in the germ descent

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, VII 2–3 (printed p. 887) and
VIII 1 (i) (printed p. 891), compares the twisted and untwisted germs
by their two Adams recurrences. The signs in those recurrences are
\((-1)^{rmd-a}\) and \((-1)^{md-a}\), where \(a=md/e\). Their quotient
is \((-1)^{(r-1)md}\), the sign by which the transfer factor changes.

`howeGermPolynomial_injective` represents each partition by the monomial
whose exponents are its part multiplicities. Sending the \(i\)-th
generator to the \(i\)-th elementary symmetric polynomial sends that
monomial to the elementary product for the partition. When there are at
least as many variables as the degree, `esymmAlgHom_injective` makes
this substitution injective. The coefficient of the original monomial
then recovers the germ value.

`howeGermDescentComparison` assumes the two signed polynomial recurrences,
the transfer-factor change and the lower coefficient identity. It moves
the lower factor through the Adams substitution, uses the sign identity,
and applies coefficient uniqueness to deduce the upper identity.
