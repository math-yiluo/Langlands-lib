# The quadratic part of the Hilbert pairing

Let \(n=2m\) and let the local field contain a primitive \(n\)-th root of
unity. In the radical splitting field, choose a root \(\beta\) with
\(\beta^n=b\). The arithmetic Artin automorphism \(\tau\) of \(a\) evaluates
the Hilbert symbol of degree \(n\) as \(\tau(\beta)/\beta\). Its \(m\)-th
power is \(\tau(\beta^m)/\beta^m\), which computes the symbol of degree two
using the square root \(\beta^m\) in the same field.

The order-two Hilbert norm-residue comparison identifies that value with the
quadratic norm-test sign. The result holds for the inverse convention
because the inverse of each quadratic sign equals that sign.
`kpQuadraticHilbertPairing` is this sign pairing with values in the group of
\(n\)-th roots of unity. This degree comparison is used in the even-degree
star normalization of Kazhdan–Patterson (1986), Theorems 2.1 and 4.1.
