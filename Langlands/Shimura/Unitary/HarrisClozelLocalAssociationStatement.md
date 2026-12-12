# Local transfer near a regular twisted norm

`Langlands.Shimura.ClozelPadicPlace.HarrisClozelLocalAssociationStatement`
states the small-support assertion of Clozel's Lemme 4.10 for the quasi-split
unitary group, with the norm hypothesis discharged in the formulation. This
module states the result only.

Let $E/k$ be a quadratic extension of nonarchimedean local fields of
characteristic zero with the module topology on $E$, and let $c$ be its
nonidentity involution. For any natural number $n$ take the antidiagonal
matrix $J$ with ones on the antidiagonal, $G=\mathrm{GL}_n(E)$,
$\theta(g)=J c(g)^{-\mathsf T}J$, $U=G^\theta$, and $N\delta=\delta\theta(\delta)$.
Fix arbitrary Haar measures on $G$ and $U$. If $N\delta$ has separable
characteristic polynomial, there is an open neighbourhood $V$ of $\delta$
in $G$ such that **every** locally constant compactly supported complex
function $\varphi$ on $G$ supported in $V$ admits an associated locally
constant compactly supported function $f$ on $U$. Shrinking $V$ preserves
this assertion. No representation or trace enters the statement.

Association is exactly `IsAssociated` of `HarrisClozelPadicNonvanishing`.
At a regular semisimple $\gamma\in U$ the stable orbital integral of $f$
vanishes if no twisted norm is conjugate to $\gamma$ in $G$. Otherwise it
equals the stable twisted orbital integral of $\varphi$ for the norm class
of $\gamma$. The sums use arbitrary supplied complete finite systems of
rational orbit representatives, centralizer Haar measures transported by
conjugation in $G$ from the same right-invariant Haar measure on $U_\gamma$,
and compatible quotient measures. The statement quantifies over these
systems without asserting their existence.

## Relation to the sources

Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), (4.15)(i)–(ii) on p. 125,
Lemme 4.10 on p. 128 and its use in the proof of Proposition 4.11 on
pp. 129–130 (`clozel-1991-selfdual-galois`, SHA-256
`9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`),
requires the stable norm to have a representative in the unitary group.
Here this follows at the level of the source mathematics as follows.
Over $E$ the unitary group becomes $\mathrm{GL}_n$, with descent action
$\theta$. The geometric class of $N\delta$ is defined over $k$ since
$\theta(N\delta)=\delta^{-1}(N\delta)\delta$. It is semisimple by regularity.
The unitary group of $J$ is quasi-split (the initial coordinate flag up to
half the dimension is totally isotropic), and its derived group becomes
$\mathrm{SL}_n$ over $E$, hence is simply connected for $n\ge 2$.
In ranks zero and one the derived group is trivial.

Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J.
49 (1982), §4, definition of c-completeness on p. 790 and Theorem 4.1 on
p. 791 (`kottwitz-1982-rational-conjugacy-classes`, SHA-256
`ec03ca86863460971ac845f2b3b85b5e046eed6e307419496027a15951ee95e3`),
therefore gives a rational representative. It is conjugate to $N\delta$
already over $E$ since both matrices are cyclic with the same characteristic
polynomial (in rank zero the group is trivial). This explains both the
absence of a represented-norm premise and why (4.15)(ii) imposes no extra
condition here. The vanishing in (4.15)(i) concerns the reverse question,
whether a given unitary class is a norm, and remains in `IsAssociated`.
