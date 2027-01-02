# Central projection of matching distributions

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.2.1 (1), printed p. 492, the change of auxiliary data must
respect the transferred generators. On pp. 494–495 MW use a fibre product
and pull back the factor by
\(\Delta_{\natural,1}(\delta_{\natural,1},\gamma_\natural)
=\Delta_1(\delta_1,\gamma)\). On p. 496 they interchange the two
projections in the evaluation of one such generator. This page gives the
calculation on one side of the change of data.

Use \(X\) for the source chart with central kernel \(A\), and \(Y\)
for the endoscopic chart with kernel \(C\) on the common upstairs group.
Use \(Z\) for a second chart on that group with kernel \(D\), requiring
that \(D\) embed as a closed subgroup after dividing by \(C\). These
three kernels model \(C_\natural,C_1,C_\natural\), respectively. Take
Haar measures \(dx,dc,dd\) on their real points. A measurable equivalence
\(e:D\to A\) carries \(dd\) to \(dx\). Write \(i_X,i,j\) for the three
inclusions and \(\chi_X,\chi,\psi\) for the respective characters.

`RealLinkedCentres` requires \(\chi_X(e(d))=\psi(d)\). For each \(d\),
the two central translations by \(i_X(e(d))\) and \(j(d)\) are linked
by the norm for \(N,Y.E\) and preserve the respective full stabilizer
measures by identity transport. The coefficient \(b\) is unchanged on
translating any matching pair. This is the factor condition suggested by
the pullback formula, since the simultaneous shift disappears on the
lower pair.

Use the Endoscopy premises `Transfer.Archimedean.OrbitalStatement` and
`Transfer.Archimedean.CentralAverageStatement`. The compact invariant
quotients use trivial orbital character and the measures of the respective
charts. Take geometric forms \(\xi,\delta\) on the first two such quotients
satisfying `RealDualMatches` for \(N,b\). In `Matches` the stable sum equals
the sum over rational source orbits with `rawFactor`, the extended
coefficient times the source root divided by the target root. Both use
the full centralizers. `RealDualMatches` means equality of the evaluations
on every matching pair, evaluating the auxiliary test by its germs along
the supporting orbits. Let \(\epsilon\) in the third compact invariant dual
agree with \(\delta\) on all compact tests. Let \(\rho,\sigma\) be the germ
projections of \(\xi,\epsilon\) to the auxiliary invariant duals of \(X,Z\).

For compact smooth tests \(f,u\) on the two upstairs groups, let \(v,g,k\)
be auxiliary tests with
\[
 v(x)=\int_A\chi_X(a)f(i_X(a)x)\,dx(a),\quad
 g(y)=\int_C\chi(c)u(i(c)y)\,dc,\quad
 k(y)=\int_D\psi(d)u(j(d)y)\,dd .
\]
These forward averages have inverse character covariance as in II.1.10
(4), printed p. 214. If \(f,g\) match, `RealProjectedMatchingStatement`
asserts integrability of the following right hand integrand and
\[
 \rho(v)=\int_C\chi(c)\,\sigma(k(i(c)\,\cdot))\,dc .
\]
Indeed the linked translations preserve matching, so the weak average
evaluating \(\rho(v)\) integrates the translated \(C\)-projection of
\(\delta\) over \(D\). Interchanging the integrations gives this formula.
The assertion is conditional on the specified matching equations. It
constructs neither the endoscopic data and factor nor a transfer for
arbitrary source tests. Comparing two systems of auxiliary data also
requires relating their matching tests.
