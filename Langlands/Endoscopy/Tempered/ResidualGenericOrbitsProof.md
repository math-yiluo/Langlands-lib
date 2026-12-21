# Genericity on every summand of a residual restriction

`Langlands.Endoscopy.Tempered.residualGenericOrbits` proves
[`ResidualGenericOrbitsStatement`](ResidualGenericOrbitsStatement.md).
The motivating application is the generic member assumption before Theorem
D.2.1 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, together with the
passage to the connected group in Remark D.2.2 (arXiv:2410.13504v3,
pp. 181–182, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
This is a deduction from the specified packet and restriction data. It
assumes the strong generic member property on a selection meeting every
restriction and establishes which parts of that property hold on all tags.

## Moving a functional between summands

Fix a full occurrence $b$ with model $\pi$ on $X$ and let $H$ be the
identity component subgroup of the full group $G$. Write $i_k,q_k$ for
the inclusion and projection of a summand $\sigma_k$ of $\pi|_H$. Each
summand has a nonzero vector by irreducibility, and $q_k i_k=1$ shows that
its image is nonzero. The full packet label supplies irreducibility of
$\pi$. By `FiniteIndexRestriction.span_orbit_eq_top` the full orbit of
that image spans $X$. Thus for any nonzero linear map $F$ on $X$ and any
summand $l$, there exist $y\in G$ and $v$ with $F(\pi(y)i_l v)\ne 0$.
Otherwise the kernel of $F$ would contain the whole span. This is
`exists_detected_translate`.

Given a nonzero $(U,\chi)$-functional on $\sigma_k$, pull it back along
$q_k$. Surjectivity of $q_k$ makes the resulting functional $F$ nonzero
by `Whittaker.HasFunctional.of_surjective`. Choose $y,v$ as above and
write $y=eh$ using the hypothesis on the Whittaker datum. Then

$$L(z)=F(\pi(e)i_l z)$$

is nonzero at $\sigma_l(h)v$. For each $u\in U$ take $u'\in U$ with
$eu=u'e$ and $\chi(u')=\chi(u)$. The intertwining identity for $i_l$
gives

$$L(\sigma_l(u)z)=F(\pi(u')\pi(e)i_l z)=\chi(u)L(z).$$

This proves `propagate_functional`. Applying it in both directions and
using `Whittaker.hasFunctional_iff_of_equiv` for the given tag
equivalences proves constancy of genericity within the restriction.

Every generic tag occurs at some $b,k$. The selection meets this same
restriction at a summand $l$, whose tag is therefore generic as well.
Its selected index must be the unique generic index $a_0$, with trivial
label. At every connected element the labels of both tags equal the same
full sign for $b$, so the original tag also has trivial label.

## The component of the representative

In even orthogonal type `ResidualComponent` takes $\epsilon=1$ on the
plus subgroup and $\epsilon=e$ elsewhere, with $e\notin H$. Since
$1\in H$, the identity representative forces membership in the plus
subgroup. No uniqueness on all tags is claimed in this case.

If $\epsilon\ne 1$, only the even orthogonal case with $\epsilon=e$
remains. The component character takes value $-1$ on both $e$ and any
$y\notin H$, so $ey\in H$. As $e^2=1$, such a $y$ equals $e(ey)$.
Multiplicity freeness makes equal full labels imply equal pairings, so
[`residualNaturality`](ResidualNaturalityProof.md) applies to the
$H$-intertwiner $P_k=i_k q_k$. It commutes with the paired action
$\langle s,\pi\rangle\pi(e)$. The sign is $1$ or $-1$, and cancellation
shows that $P_k$ commutes with $\pi(e)$.

The map $P_k$ is nonzero since it fixes the image of $i_k$. If $l\ne k$,
then $P_k i_l=0$ by orthogonality. Equivariance under $H$ gives
$P_k\pi(y)i_l=0$ for $y\in H$, and commutation with $\pi(e)$ extends
this vanishing to $y=e(ey)$ outside $H$. This contradicts
`exists_detected_translate` with $F=P_k$. Thus `subsingleton_of_commuting`
gives at most one summand in each restriction. Since every tag occurs and
the selection meets each restriction, every tag is selected. Every generic
tag consequently equals `pick` applied to $a_0$, which is generic and has
trivial label. This proves `Generic.SmoothStrong` on the entire family.
