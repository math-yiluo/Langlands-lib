# Exchanged summands of a reducible restriction

The reducible restriction case of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition B.3.2(2b),
uses an irreducible constituent of the restriction of the inducing representation.
This module derives the corresponding `SupportModel` by elementary Clifford theory.
The group need only have the two cosets and outside involution of `IndexTwo`.

Let $\rho$ be irreducible on $G$ with a nonzero proper $H$-subrepresentation $S$.
Such an $S$ exists if restriction is reducible (`exists_first`). Write $E=\rho(\epsilon)$.
The subspace `other` consists of vectors $v$ with $Ev\in S$, hence equals $ES$.
It is $H$-stable by conjugation. Both $S\cap ES$ and $S+ES$ are also $E$-stable,
so the two cosets show they are $G$-stable. The former is proper and the latter is
nonzero. Thus $V=S\oplus ES$ (`isCompl_other`). If $R$ is nonzero inside $S$, then
$V=R\oplus ER$ as well. Projecting this sum to $S$ along $ES$ proves $S=R$.
The resulting atom gives `irreducible_first`.

`restrictionPair` takes the ordinary inclusion and the projection $p$ along $ES$.
On the decomposition $y+z$ with $y\in S$, $z\in ES$, the projection selects $y$,
commutes with $H$, and satisfies $p+EpE=1$. This construction works for any chosen
proper nonzero subrepresentation. In `twistOfReducible` the existence result gives
a choice of such a subrepresentation, and `Support.twistEquiv` uses $p-EpE$ to
identify $\rho$ with its quotient-character twist.
