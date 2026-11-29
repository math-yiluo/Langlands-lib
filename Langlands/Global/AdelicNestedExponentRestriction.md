# Restriction of polynomial orbits along nested standard parabolics

Let \(Q \subseteq P\) belong to a standard parabolic family of a connected
reductive group. The embedding \(A_P \to A_Q\) of their split components
determines the restriction of a raw exponent of \(Q\) to \(A_P\).
The linear map `nestedExponentRestrict` expresses this restriction as a
complex character parameter of \(P\). The characterization
`parameterRestrict_nestedExponentRestrict` identifies its pullback to \(A_P\)
with the pullback of the given \(Q\)-parameter along \(A_P \to A_Q \to Q\).

The integral character restriction along \(A_P \to P\) is injective and has
finite index in the character lattice of \(A_P\). The index is finite
because all Levi characters extend to \(P\) and restriction from the Levi
to its split component has finite-index image. The proof of complex
bijectivity uses flatness over \(\mathbb Z\) for injectivity. For a pure
tensor \(z \otimes \chi\), it lifts the index multiple \(d\chi\) and divides
the scalar \(z\) by \(d\). Tensor induction then gives surjectivity.

Over a number field, `NestedPolynomialOrbitRestrictionStatement` and
`nestedPolynomialOrbitRestriction` carry a polynomial orbit from the
positive adelic split component of \(Q\) to that of \(P\) with the same
degree bound. For a positive point of \(A_P\), the two ambient left shifts agree.
Functoriality identifies the powers of the raw exponents at the two points.
The logarithm at the \(Q\)-point is obtained from that at the \(P\)-point by
the real-linear inverse of character dual restriction followed by the
covariant log map along \(A_P \to Q\). Composing the orbit polynomial with
this linear map preserves its degree bound.

`nestedExponentRestrict_halfModulusParameter` identifies the restriction
of \(\rho_Q\) with \(\rho_P\). It uses
`standardNestedHalfModulusCompatibility` in universe zero to equate
the half moduli on compatible positive points, and detection of complex
parameters by those points to obtain equality of parameters.
Consequently an exponent written as \(\mu+\rho_Q\) has restricted raw
parameter \(\mu|_{A_P}+\rho_P\).

This proves the restriction step in the exponent formula of Lapid,
*On the asymptotic inner product of truncated Eisenstein series*,
Proposition 4 and (13), printed pp. 321–322. The polynomial orbit argument
also preserves the degree bound when passing to the smaller split
component in Delorme, *On the spectral theorem of Langlands*, §4.1,
(4.2)–(4.4).
