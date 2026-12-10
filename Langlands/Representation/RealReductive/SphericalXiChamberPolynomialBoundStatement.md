# Polynomial bound for the elementary spherical function on the closed chamber

`IwasawaCoordinates.SphericalXiChamberPolynomialBoundStatement` uses an Iwasawa
coordinate system \(d\), a basis \(b_i\) of its nilpotent Lie algebra, and
linear forms \(\alpha_i\) on its split subspace. Each form is positive on the
chosen direction, and \([H,b_i]=\alpha_i(H)b_i\) for every split element \(H\).
These forms list the positive restricted roots with multiplicity. The
condition \(\alpha_i(H)\geq 0\) for every \(i\) defines the closed positive
chamber. The statement gives \(C>0\) and \(m\in\mathbb N\) such that throughout
this chamber,

\[
  \Xi(\exp H) \leq C e^{-\rho(H)} (1+\sigma(\exp H))^m .
\]

Here `d.rho` is half the restricted-root trace in the positive nilpotent
Lie algebra, and `R.cartanLength` is the length from the positive trace form
on the ambient algebra. The bound is on the ambient real reductive group,
for all choices of Iwasawa coordinates.

The estimate is the upper inequality in Wallach, *Real Reductive Groups I*
(1988), §4.5.3, printed p. 126. Its proof invokes §4.3.5 under the
hypothesis \(G^\circ={}^{0}(G^\circ)\) in §4.3.1. The parameter-zero
integral in §3.6.1(3) uses `NAK` order. Its split factor agrees with the
one in `ANK` order because \(A\) normalizes \(N\).

The `ANK` homeomorphism restricts to \(G^\circ\) with compact factor
\(K^\circ=K\cap G^\circ\), since the split and nilpotent factors are
connected. Write \(k=u k_i\) for the finitely many cosets \(K^\circ k_i\),
with \(u\in K^\circ\). For \(a=\exp H\), right \(K\)-invariance
of the projection identifies its value at \(k a\) with its value at
\(u(k_i a k_i^{-1})\). Normalized Haar integration on \(K\) gives the
mean of the connected integrals at these conjugates. The connected
parameter-zero integral for fixed \(K^\circ\) is independent of the
Iwasawa pair \((A,N)\). Any two such pairs are conjugate by \(K^\circ\),
by conjugacy of maximal split subspaces and Weyl chamber transitivity
(Wallach, §2.1.9–10). Changing the pair by such a conjugation changes
the argument by a \(K^\circ\)-conjugation, which leaves the integral
invariant by bi-\(K^\circ\)-invariance. For the summand at \(k_i a k_i^{-1}\)
one can therefore use the pair transported by \(k_i\), with
\(\operatorname{Ad}(k_i)H\) in its closed positive chamber. This transport
preserves the root trace and Cartan length.

On \(G^\circ\), project to the connected semisimple adjoint quotient,
as in the split centre and central quotient reductions in Harish-Chandra,
*Discrete series for semisimple Lie groups II* (1966), §7, pp. 15–17.
The Iwasawa factors project to the quotient factors. The differential
identifies the positive nilpotent Lie algebras and their restricted
weights, so \(\rho\) factors through the quotient split projection.
Normalized Haar measure on \(K^\circ\) pushes forward to normalized Haar
measure on the quotient compact factor. These identities give the quotient
formula for \(\Xi\), with the central split directions in the kernel.
The semisimple quotient has no continuous split characters, so the
hypothesis in Wallach's coefficient estimate holds there.

The Cartan length on the original split subspace is a Euclidean norm.
The quotient map on the split Lie algebra is linear. The logarithm of
Wallach's group norm on the quotient split exponential is bounded by a
constant times the original length, using the finitely many weights of
the defining representation (Wallach, §2.A.2). This comparison allows
the polynomial factor to be written in terms of the original length and
its exponent to be increased to a natural number. Taking the maximum
degree and constant over the finitely many chamber estimates bounds the
compact average.

- `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
- `harish-chandra-1966-discrete-series-ii`, SHA-256
  `3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`.
