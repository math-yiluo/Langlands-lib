# Index real test functions for the Harris similitude group

`Langlands.Shimura.KottwitzReal.HarrisKottwitzIndexRealTestsStatement` is the
real-place input for two trace comparisons of Kottwitz. The algebraic
coefficient \(\xi\) is the complexification of the finite-dimensional
representation `ρ` and is irreducible on complex points.
The statement assumes `[FiniteDimensional L W]` on the coefficient space \(W\).
The rank alternative is \(n\ge 3\) or the presence of a real place other than
the distinguished one. The statement supplies a character \(\chi\) of the full
real centre acting on \(\xi\) and works for every Haar measure \(\mu\) on the slice
\(G_1=\{g\in G(\mathbb R):|\nu(g)|=1\}\). It supplies compatible measures for
every semisimple stable class and two smooth tests \(f_1,f_2\) with compact
support on \(G_1\) and covariance by \(\chi\) under positive real scalars.

Each test satisfies `HasStableOrbitalValues` for every compatible choice of
class measures. This includes orbital integrability and the signed stable
sum, which is zero for a nonelliptic semisimple class and
\(e(I)\operatorname{tr}\xi(\gamma)/\operatorname{vol}(A_G(\mathbb R)^0\backslash I(\mathbb R))\)
for an elliptic class. Here \(I\) is the compact inner form modulo the positive
split centre in the measure convention of `HarrisKottwitzRealTests`.

The spectral clauses concern irreducible admissible `RealRepresentation`s
with central character \(\chi^{-1}\), using trace-class integration against
\(\mu\). Off the infinitesimal character of \(\xi^\vee\), both traces are zero.
At that infinitesimal character \(f_1\) has integer trace. Throughout the
specified central character, the relative cohomology in every degree is
finite-dimensional and the trace of \(f_2\) is the alternating sum of its
dimensions divided by \(n\). The sum uses degrees \(0\) through \(2(n-1)\).

The Euler–Poincaré integrality comparison uses the common stable orbital
values and spectral vanishing to apply pseudo-stabilization to \(f_1,f_2\).
After isolating a finite adelic part, this equates the weighted sum of the
integer traces to the normalized Euler–Poincaré sum. The matched
Hecke–Frobenius trace comparison uses the stable orbital values and the
normalized Euler–Poincaré trace of \(f_2\).

## Index and Euler–Poincaré functions

The proposed construction of \(f_1\) uses a Labesse index function for one
chamber. For the Harris Hermitian domain, write \(\mathfrak p^-\) for the
antiholomorphic tangent space and \(E'\) for the \(K_\infty\)-subrepresentation
of \(\xi^\vee\) annihilated by \(\mathfrak p^-\). The index is the Euler
characteristic of \(\operatorname{Hom}_{K_\infty}(\bigwedge^\bullet\mathfrak p^-
\otimes E',P)\), with \(P\) taken on its \(K_\infty\)-finite vectors. Labesse's
Propositions 2, 4 and 5 give the infinitesimal character restriction, the
smoothing of the compact-subgroup measure by a multiplier, and its index
trace. In Labesse's Proposition 11 the function indexed by \(F\) computes
cohomology with \(P\otimes F^\vee\). The proposed \(f_2\) uses \(F=\xi^\vee\)
and divides the resulting Euler–Poincaré function by \(n\). Labesse's §6
starts with a connected, simply connected semisimple algebraic group over
\(\mathbb R\). Applying that construction to the Harris norm-one slice
with a fixed central character is part of the proposed adaptation. In the
regular elliptic calculation the compact-subgroup characters are summed
over the classes in the stable class, with the Weyl character formula
giving the coefficient trace. The semisimple extension uses the elliptic
limit and nonelliptic vanishing expressed in
`HarrisStableOrbitalEllipticLimitStatement` and
`HarrisStableOrbitalNonEllipticVanishingStatement`.

## Sources

- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665. Printed p. 657 gives
  the integer and vanishing traces used in the integrality argument.
  Lemma 3.1, printed p. 659, gives the stable orbital values of the
  signed test, which its average shares. Lemma 3.2 on that page gives the normalized
  Euler–Poincaré trace of the average. Lemma 4.2, printed pp. 660–661,
  uses the common stable orbital values to compare their automorphic
  traces. In §5, equation (5.1) involves the coefficient trace and a
  volume, and (5.2) and (5.3) use the signed member \(f_\infty\).
  After (5.4) Kottwitz applies Lemma 4.2 to the real trace. The
  Harris formulation places the shared stable orbital values and the
  normalized Euler–Poincaré trace on \(f_2\).
  Source ID `kottwitz-1992-lambda-adic-simple-shimura`.
  File `Kottwitz--On the lambda-adic representations associated to some simple Shimura varieties--1992.pdf`.
  SHA256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann.
  291 (1991), 607–616. Section 2 and Propositions 2, 4 and 5, printed
  pp. 609–611, give the compact-subgroup index and its regularized trace.
  Proposition 8, printed p. 613, computes the chamber sign.
  Proposition 9, printed p. 614, uses it to normalize the index function
  at a regular parameter. Propositions 10 and 11 on p. 614 describe
  the cohomological interpretation and the Euler–Poincaré test.
  Source ID `labesse-1991-pseudo-coefficients-tres-cuspidaux`.
  File `Labesse--Pseudo-coefficients tres cuspidaux et K-theorie--1991.pdf`.
  SHA256 `dd9de6d6e201eba79be88239c926c698a815a3a1a4712f3308437b153fc7926a`.
