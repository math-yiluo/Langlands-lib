# Separating the diagonal term in singular descent

`Langlands.Stabilization.Ordinary.Local.SingularGermDescentStatement`
is a criterion for passing from an expanded regular identity to descent at a
singular class. It concerns one fixed ambient test at a time.

## Local data

Use the quotient test spaces of `Langlands.Endoscopy.SimultaneousTransfer`
and the local quotients of `Langlands.Endoscopy.Weighted.OrbitalGerm`.
Let \(C:A.Q\to B.Q\) implement a finite matching row on the specified
regular locus of \(B\). In the induction application \(C\) is a constant term
and its transpose sends a distribution on the smaller Levi to the induced
distribution. The same criterion applies to other matching maps.

Let \(F,H\) be filters on the regular indices of \(A,B\), respectively.
Assume both local test quotients by eventual vanishing are finite dimensional.
The supports of the rows on the regular locus tend to \(F\) along \(H\),
and eventual vanishing along \(H\) on this locus detects vanishing along
\(H\) on all indices. Choose orbital germs \(g,h\) for these filters.
Each takes values in the corresponding annihilator of the vanishing space
and agrees with the regular evaluations eventually on each test.
`projectGerm` gives this same map with codomain restricted to the annihilator.

Write \(P,Q_k\) for linear functionals on the local distribution spaces of
\(A,B\) respectively, and let \(d_k\) be complex coefficients on a finite
index set. Suppose that eventually on the regular locus of \(B\), with
\(e_i=B.\mathrm{eval}(i)\), the identity

\[
 P(g(C^*e_i))+r_i
 =\sum_k d_k\bigl(Q_k(h(e_i))+s_{k,i}\bigr)
\]

holds. The terms \(r_i,s_{k,i}\) collect the contributions outside the
diagonal germs and can depend on the fixed test. Then \(C^*\) maps the local
dual for \(H\) into the local dual for \(F\). The identity

\[
 P(C^*\delta)=\sum_k d_k Q_k(\delta)
\]

for every local distribution \(\delta\) for \(H\) is equivalent to
\(r_i=\sum_k d_k s_{k,i}\) eventually on the regular locus along \(H\).

## Origin and scope

Arthur, *A stable trace formula III*, §3, pp. 34 and 38, applies descent
to induced distributions. The ordinary, endoscopic and stable formulas
have the shapes of (4.5), (7.2), (7.3) and (7.3′) in Arthur, *On the
transfer of distributions: weighted orbital integrals*, pp. 43 and 62.
In such a comparison the \(Q_k\) include evaluation on the relevant
constant terms, and \(d_k\) encode the descent factors. The distinction
between the diagonal and higher terms comes from the distribution-valued
expansions in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue* I, II.2.3–6, and their use in II.2.8–12.

This is a derived linear criterion. It does not assert the expanded
identity or the equality of higher terms for particular groups.
In particular, II.2.11 uses singular descent from II.1.7, so using that
induction formula to establish the very same descent via this criterion
would be circular.
