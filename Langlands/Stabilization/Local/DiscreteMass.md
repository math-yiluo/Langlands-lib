# The multiplicity factor and absolute convergence for fixed isotypic parts

`Langlands.Stabilization.Local.DiscreteMass.Statement` gives the
fixed-isotypic calculation and the summation step in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.3,
pp. 1231–1232, (1)–(4).

## Normalization

Use the normalized automorphic action of the `AdelicDiscreteModel` of a
twisted group over a number field. This is the central character twist of
the right action on the canonical \(L^2\) quotient in X.5.1,
pp. 1203–1206. The origin is rational. The frequency \(p\) in the
Euclidean space of invariant heights amounts to the parameter
\(\lambda(H)=-2\pi i\langle H,p\rangle\). The measure on frequencies
is Euclidean volume. With
\(\Delta=|\det(1-\theta\mid\mathfrak a_M/\mathfrak a_{\tilde M})|\),
`NormalizedDiscrete.Datum.test_apply` gives the test integrated
against the action with adelic Haar measure as
\[
 \Delta^{-1}\exp(-2\pi i\langle H_{\tilde M}(g),p\rangle) f(g).
\]
The factor \(\Delta^{-1}\) of X.5.1, p. 1206 occurs once in
\(X_p(f)\), including at \(p=0\). It is therefore already in each
trace below and in `Fixed.character` in the rapid decay hypothesis.
It is independent of the multiplicity factor.

`Fixed` selects a unit vector in an irreducible subrepresentation
\(\pi\) and a unitary self-intertwiner \(A\) with the prescribed
twisted covariance. Its multiplicity space has finite dimension
\(m(\pi)\). The operator on this space sends an intertwiner \(T\)
to \(UTA^{-1}\), where \(U\) is the covariant unitary `L.B.U`
of the normalized datum. The argument holds for any such \(U\).
Application to the automorphic action of X.5.1, p. 1204 takes the
unitary from \(\phi(g)\mapsto\omega(\delta^{-1}g\gamma)
\phi(\delta^{-1}g\gamma)\) at the chosen origin, in the normalized
model. Covariance alone does not identify this particular operator.
Write \(z\)
for its trace. Then \(|z|\le m(\pi)\), and \(|z|\) is independent
of \(A\). For any integrable adelic test and any frequency for which
the twisted compression to the isotypic space is trace class, the
single-copy compression is trace class and
\[
 \operatorname{tr}_{A^2[\pi]}(X_p(f)U)
   = z\,\operatorname{tr}_{\pi}((X_p(f))_\pi A).
\]
The two traces are `Fixed.value` and `Fixed.character`. The input
statements `FixedIsotypicTraceStatement` and `MultiplicityTwistStatement`
describe isotypic factorization and the unitary action on multiplicities.

## Summation

Take a family of such representations, for example those selected by
level and compact types. For nonnegative sizes \(r_i\) and a natural
number \(k\), `Counting` is the summability of
\(m_i/(1+r_i)^k\) in (2). It implies summability with \(m_i\)
replaced by \(|z_i|\) as in (3). The calculation works for any
nonnegative sizes, including the norms of the infinitesimal characters.

Assume the trace-class condition throughout and almost everywhere
strong measurability of the single-copy traces. `Rapid` is (4), the
bound by \(C_N(1+r_i+\|p\|)^{-N}\) for every natural \(N\), uniformly
in \(i,p\). Then each isotypic trace is integrable, their absolute
values are summable at every frequency and
\[
 \sum_i \int |\operatorname{tr}_{A^2[\pi_i]}(X_p(f)U)|\,dp
 < \infty .
\]

This implication concerns the normalized discrete action. The
counting estimate, the local estimates for the epsilon tests, and the
additional induced terms of the trace-discrete spectrum require
separate arguments.
