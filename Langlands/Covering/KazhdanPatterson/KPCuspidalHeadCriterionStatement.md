# Reduction of the cuspidality criterion for lifts of segment heads

`KPCuspidalHeadCriterionStatement` isolates the first two implications in
`KPSegmentHeadCorrespondenceStatement`. It is a conditional version of the
cuspidality assertions in Zou, *Local metaplectic correspondence and applications*,
Proposition 3.16 (1), pp. 17–18. It uses the same characteristic-zero local field,
primitive root of unity, Hilbert pairing convention, family of covers and faithful
coefficient character as that statement.

Let the linear segment have length $m$ and base of rank $R$ with scalar character
$\omega_\rho$. Its head has scalar character trivial on $\mu_n$. Write $s$ for the
order of $\omega_\rho|_{\mu_n}$. If an irreducible genuine quasicuspidal
representation lifts to the head, then $s=m$. Conversely, if $s=m$, every genuine
irreducible essentially square-integrable representation lifting to the head is
quasicuspidal. Essential square-integrability here is modulo the center for every
Haar measure on the central quotient.

The hypotheses are `KPHeadMaximalJacquetLiftStatement` and
`AllFieldBZ.SegmentHeadSquareIntegrableStatement`. The reason for this reduction
is that the scalar character formula gives $s\mid m$, while the maximal Jacquet
formula detects precisely the proper cuts at positive multiples of $sR$.
An irreducible quasicuspidal lift is admissible by the lifting relation and can
be treated by Casselman sufficiency after a central unitarizing twist. Thus the
Jacquet formula applies in both directions. The assertion concerns only
cuspidality and imposes no existence conclusion for lifts.
