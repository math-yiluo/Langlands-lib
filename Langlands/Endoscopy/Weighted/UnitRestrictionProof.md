# Restricting a twisted unit integral: proof

`Langlands.Endoscopy.Weighted.unitRestriction` proves
[`UnitRestrictionStatement`](UnitRestriction.md), the change of quotient in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, p. 145,
from (2) to (3). The notation is that of the statement: the closed embedding
\(j:D\hookrightarrow G\), the compact open subgroup \(K\) and origin \(b\) of
the twisted unit, the subgroup \(T=\operatorname{Stab}_D(X)\) and its image
\(S=j(T)\), and \(f(g)=1_{Kb}(g^{-1}\delta g)\).

## Invariance of the twisted coset under \(K\)

`TwistedUnit.conj_mem_iff` shows that for \(\kappa\in K\) a point \(p\) lies
in the twisted coset \(Kb\) if and only if \(\kappa^{-1}p\kappa\) does. If
\(p=kb\) with \(k\in K\), then
\(\kappa^{-1}p\kappa=\kappa^{-1}k\,(b\kappa)\) by the commutation of the two
actions. The equality \(Kb=bK\) recorded in `TwistedUnit.normalizes` gives
\(b\kappa=k'b\) with \(k'\in K\), so
\(\kappa^{-1}p\kappa=(\kappa^{-1}kk')b\in Kb\). The converse applies this to
\(\kappa^{-1}\) and uses `TwistedSpace.conj_mul`. `TwistedUnit.test_conj`
deduces that the characteristic function `TwistedUnit.test` is invariant
under conjugation by \(K\):
\(1_{Kb}(\kappa^{-1}p\kappa)=1_{Kb}(p)\).

## The integration step

The proof applies `IsCompatible.integral_descend_eq_of_compactOpen` of
[the compact open descent](../../Analysis/Local/QuotientCompactOpenDescent.md)
with \(H=D\), the compact open subgroup \(K\), the closed subgroup \(T\), the
stabilizer measures \(ds\) and \(dt\) with equal pushforwards to \(G\), and
the compatible quotient measures \(\nu\) on \(S\backslash G\) and \(\nu'\) on
\(T\backslash D\). The Haar conditions on \(dg\) and \(ds\) come from
`UnitQuotientMeasures`. The function on \(G\) is
\(\Phi(g)=f(g)\omega(g)v(g)\). It is left \(S\)-invariant because \(S\)
centralizes \(\delta\), \(\omega\) is trivial on \(S\) and \(v\) is left
\(S\)-invariant. Its descent is `twistedIntegrand` by definition. It is
supported in \(j(D)K\) because \(f\) is. Its measurability and the
integrability of its descent are hypotheses.

The function on \(D\) is
\[
 \Psi(d)=1_k(d^{-1}X)\,\omega(j(d))\,v(j(d)).
\]
For \(\kappa\in K\),
\[
 \Phi(j(d)\kappa)=f(\kappa^{-1}j(d)^{-1}\delta j(d)\kappa)\,
 \omega(j(d))\omega(\kappa)\,v(j(d)\kappa)=\Psi(d),
\]
by `TwistedUnit.test_conj`, the triviality of \(\omega\) on \(K\), the right
\(K\)-invariance of \(v\) and the hypothesis
\(f(j(d))=1_k(d^{-1}X)\). Hence the average
\(\int_K\Phi(j(d)\kappa)\,dg(\kappa)\) is \(dg(K)\,\Psi(d)=\Psi(d)\). The left
\(T\)-invariance of \(\Psi\) follows from the fact that \(\Psi(d)\) is the
value at the coset \(Td\) of the product of
`ActionOrbital.orbitFunction` and `restrictedWeight`.

The cited theorem gives
\[
 \int_{S\backslash G}\Phi\,d\nu
 = dd(j^{-1}(K))^{-1}\int_{T\backslash D}\Psi\,d\nu' ,
\]
and the coefficient is one because \(j^{-1}(K)\) has mass one. On each coset
the descent of \(\Psi\) agrees with the product of the orbit function of
\(1_k\) and `restrictedWeight`, which gives the asserted equality.
