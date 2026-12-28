# The rational formula from one central presentation

This is a sufficient condition for the central case of Arthur, *A stable
trace formula II. Global descent formulas*, §2, pp. 25–28, Corollary
2.2(a), (2.8). It uses the change of presentation for elliptic
distributions (II, (2.1)–(2.3)) and coefficient recursion in *A stable
trace formula I. General expansions and coefficients*, §7.

Fix an admissible ordinary label \(e\) and an `InvariantTerm` \(Y\)
with a `CentralPresentation` \(P\). In particular the shift is by a
bounded rational central point, equal in the indicated component to
the lift used by \(Y\), and the regular germs agree after translation
and change of presentation. Assume a solution of the coefficient system
and `InvariantForms` for the central translations. `InvariantTransport`
requires, in the quasi-split case, equality of the invariant elliptic
forms on admissible descendant tests under the test map to the ambient
group.

The shift and the localization equation of \(Y\) give `P.origin`.
The image of a central section under the quotient is central.
Localization now shows that the semisimple part of \(e\) is central in
the quotient. Hence the rational fibre is a subsingleton and contains
the class of the origin. At any levels hyperspecial outside \(S\), the
origin has a bounded representative with identity conjugator.
Conjugacy invariance of the quotient indicator gives `weight_one` for
every outer representative.

`coordinate` compares the ambient endoscopic elliptic coefficient with
the descendant coefficient at the unipotent coordinate of \(Y\).
For a non-quasi-split ambient group this is `nonquasi`, using the proper
contribution. In the quasi-split case `CentralTransfers.endoscopic`
implements central covariance, `coordinate_eq` identifies the translated
label, and `EllipticTransport.endoscopic` applies to the unipotent
coordinate, which is admissible.

The full centralizer is connected, so the rational denominator is one
and the local orbit contributes exactly this coefficient. `orbit`
allows any coordinate realizing the Jordan decomposition. `descent`
sums over the one class, proving finite support and (2.8) for any
function whose value on that class is the specified orbit value.
The argument works at fixed \(S\) with the stipulated presentation.
It does not construct that presentation or cover an empty rational
fibre.
