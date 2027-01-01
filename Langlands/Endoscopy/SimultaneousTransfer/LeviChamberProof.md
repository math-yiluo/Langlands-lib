# Proof of rational descent for geometric chambers

`leviChamber` proves [`LeviChamberStatement`](LeviChamber.md) for a
geometric chamber $C\subseteq M(K)$, where $K=\bar F$ and $F$ is a
nonarchimedean local field of characteristic zero. Write $i:M\to G$
for the group inclusion and $j(m)=i(m)z$ for the twisted chart. Both
maps are injective and commute with Galois since $i$ is a closed
immersion defined over $F$ and $z$ is rational. With the right actions
$q^x=x^{-1}q\alpha(x)$ and $m^a=a^{-1}m\beta(a)$, the twist relation
$i(\beta(a))=z\alpha(i(a))z^{-1}$ gives $j(m^a)=j(m)^{i(a)}$.

## Lifting the Levi coset

`ChamberDescent.leviLift` isolates the flag and retraction argument of
[`LeviClassDescent`](LeviClassDescent.md). It works over any field of
characteristic zero for a connected reductive $G$, a represented dynamic
parabolic $P$ and a rational Levi $M$ of $P$. In the chamber application,
[`LeviPerturbation.invariantCocharacter`](LeviSeparation.md) supplies the
cocharacter presenting $P$. Suppose $x\in G(K)$ satisfies
$x\sigma(x)^{-1}\in i(M(K))$ for every $\sigma\in\operatorname{Gal}(K/F)$.

The [flag projection](../../GroupScheme/Dynamic/FlagQuotientProof.md)
has $\pi(u)=\pi(v)$ precisely when $u^{-1}v\in P(K)$. Taking $u=x^{-1}$
and $v=\sigma(x)^{-1}$ shows that $\pi(x^{-1})$ is Galois fixed.
`descendPoint` factors this geometric point through the residue field
of its image. The residue field map takes values in the fixed field $F$
and hence defines an $F$-point with the required extension.
`parabolicLift` evaluates a local section at this rational flag to give
$g_0\in G(F)$ with $\pi(g_0)=\pi(x^{-1})$, so $p=xg_0\in P(K)$.
Apply the [Levi retraction](../../GroupScheme/Rational/LeviRetraction.md)
to $p$ to obtain $a\in M(K)$.
Since $p\sigma(p)^{-1}=x\sigma(x)^{-1}$ is in the Levi, the retraction
shows that this element is $i(a\sigma(a)^{-1})$. Thus $i(a)^{-1}x$ is
Galois fixed and descends to $g\in G(F)$. This gives $x=i(a)g$.

## Incidence and transporters

Rational incidence implies geometric incidence by extension of scalars.
For the reverse direction, invert a geometric conjugator to write
$j(m)^x=q$ with $m\in C$ and $q$ rational. Applying $\sigma$ gives
$j(\sigma m)^{\sigma(x)}=q$, so $j(m)^{x\sigma(x)^{-1}}=j(\sigma m)$.
Both Levi points are in $C$, so the transporter condition gives precisely
the coset hypothesis above, with no regularity assumption. With $x=i(a)g$,
we have $j(m^a)=q^{g^{-1}}$. The left side determines $m^a$ uniquely,
so $m^a$ is Galois fixed and descends to $M(F)$. Stability of $C$ under
Levi conjugation gives the required chamber membership.

Finally, for rational $m,n$ in the chamber and a rational transporter
$x$ between $j(m)$ and $j(n)$, its extension is $i(t)$ by separation.
Injectivity of $i$ forces $t$ to be Galois fixed. Descending $t$ gives
the rational lift, and equivariance and injectivity of $j$ give the
conjugation equation in the Levi.
