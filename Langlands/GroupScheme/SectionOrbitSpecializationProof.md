# Specializing stabilizer containment using pairs of transporters

`Langlands.GroupScheme.ActionStabilizer.sectionOrbitSpecialization` proves
`SectionOrbitSpecializationStatement` over any algebraically closed field
$k$. The key is to factor a single morphism through the closed subgroup
$i\colon B\to G$ on a smooth space of pairs. Pulling back that factorization
then works even on nonreduced tests.

## A universal stabilizing element

Write $f(h,c)=h\cdot\epsilon(c)$ for the smooth section orbit map. Pull it
back along $x\colon T\to Z$ and form the fibre square

$$
P=(G\times_k C)\times_Z T,\qquad p\colon P\to T,\qquad
Y=P\times_T P,\qquad \pi=p\circ\operatorname{pr}_2\colon Y\to T.
$$

The lemma `smooth_snd` applies smooth base change first to $f$ and then
to $p$. Thus both $p$ and $\operatorname{pr}_2$ are smooth, so $\pi$ is
smooth. Invariance of $\chi$ and the section equation give
$\chi\circ f=\operatorname{pr}_2$ by `sectionOrbit_comp`. Consequently,
if $u,v$ denote the two group coordinates on $Y$ and $y=x\circ\pi$,
the lemma `transporter` gives

$$
u\cdot\epsilon(\chi(y))=y=v\cdot\epsilon(\chi(y)).
$$

The action law now shows that $r=uv^{-1}\colon Y\to G$ fixes $y$.

## From rational points to a factorization

The lemma `factor_of_dense` first proves that the underlying image of $r$
lies in the image of $i$. Otherwise the open subset
$V=r^{-1}(G\setminus i(B))$ is nonempty. Smoothness makes $\pi(V)$ open
in $T$, so it contains a rational parameter $a$ at which every rational
stabilizer element of $x(a)$ belongs to $B(k)$. The restriction
$V\to T$ is locally of finite type. Since $k$ is algebraically closed,
`exists_rationalPoint_lift_of_mem_range` gives a rational point $z$ of
$V$ over $a$. Naturality of the action shows that $r(z)$ fixes $x(a)$,
contradicting the definition of $V$.

Since $T$ is smooth over $k$, so is $Y$. Hence $Y$ is reduced by
`isReduced_of_smooth_over_field`. The lemma
`FiniteIndexTransfer.exists_lift_of_range_subset` now turns the image
containment into a factorization of $r$ through the closed immersion $i$.
The lift is over $k$ because both $i$ and $r$ are over $k$.

## Pullback to an arbitrary test

Let $t\colon W\to T$ and let $q\in G(W)$ carry $\epsilon(\chi(x(t)))$
to $x(t)$. If $g\in G(W)$ stabilizes $x(t)$, then $gq$ also carries that
section value to $x(t)$. Pairing each transporter with $\chi(x(t))$
gives two points of $P$ over $t$, hence a map $w\colon W\to Y$ with
group coordinates $(gq,q)$. Since $r\circ w=(gq)q^{-1}=g$, the
factorization pulls back to give $g\in B(W)$, expressed in Lean as
membership in the range of $i$ on $W$.
