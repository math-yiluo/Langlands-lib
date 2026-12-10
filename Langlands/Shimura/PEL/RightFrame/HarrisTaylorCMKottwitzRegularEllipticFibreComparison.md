# Comparison on a regular elliptic fibre

Fix a regular rational stable class and an ordinary conjugacy class away from
\(p\) with the matching stable components. The geometric fibre normalization
uses one rational lift for the away orbital integral. It writes the elliptic
geometric fibre sum as the product of the relative Hasse multiplicity, finite
centralizer covolume, away orbital integral and coefficient trace, times a sum
of ordinary orbital integrals at \(p\).

`regularEllipticFibreComparison` constructs the reference tangent volume from
the \(p\)-factor of the reference Haar. It uses that volume for the geometric
representatives and the actual twisted centralizer Haar measures of the count
triples. The supplied local matching, commutative sign identity and inner-form
models identify the ordinary sum with the sum of twisted integrals of the count
test. Finite norm representatives give finiteness of the count fibre. The
characteristic double-coset test makes the twisted integrals nonnegative real
numbers, so the comparison uses the complexification of their real sum. The
reference-weight identity gives the same common weight for each individual count
term, using the supplied constancy of relative Hasse multiplicity and transports
of the finite Haar factors.

This is the fixed-fibre comparison in the grouping of Kottwitz's point-count
formula and geometric terms. See Kottwitz, *Points on some Shimura varieties
modulo primes*, J. Amer. Math. Soc. **5** (1992), §§19.2–19.5, and *On the
λ-adic representations associated to some simple Shimura varieties*, Invent.
Math. **108** (1992), Lemmas 3.1 and 4.1 and formulas (5.1)–(5.2).
