# Twisted points and the finite component average

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §8.1, pp. 136–138, describes the groupoid of points of a quotient
and uses its character-weighted count in 8.1.6. Here the geometric point set
$M$ has a left action of $P$. Write $\sigma$ for geometric Frobenius on $P$
and $\tau$ for its action on $M$. Thus $\tau(hm)=\sigma(h)\tau(m)$.

A `TwistedPoint` is a pair $(m,p)$ with $p\tau(m)=m$. In `TwistedGroupoid`
an arrow labelled $h$ sends it to $(hm,hp\sigma(h)^{-1})$. The automorphism
labels are precisely those $h$ fixing $m$ and satisfying $hp=p\sigma(h)$.
For commutative $P$ these are the Frobenius-fixed elements of the stabilizer.
For any invariant character $\chi$ with values in the units of a field,
`twistWeight` assigns $\chi(p)$ to $(m,p)$. Invariance follows from
$\chi(h)=\chi(\sigma(h))$. In terms of arithmetic Frobenius the point equation
reads $\tau^{-1}(m)=\sigma^{-1}(p)m$.

## The arithmetic reduction

`ComponentAverageStatement` isolates a group-theoretic step toward 8.1.6 for
schemes. Suppose $P$ is commutative and $c:P\to B$ is a Frobenius-equivariant
surjection onto a finite commutative group with a set section $s$. Write
$U=\ker c$. Assume that $h\mapsto h\sigma(h)^{-1}$ maps $U$ onto $U$ and
that $U^\sigma$ (`FixedKernel`) and each set
$M_b=\{m:s(b)\tau(m)=m\}$ (`FixedTwist`) are finite. The statement asserts
finiteness in the sense of `Langlands.GroupoidCardinality.IsFinite` and,
for every invariant character $\kappa$ of $B$ over a characteristic-zero field,

$$
 |U^\sigma|\sum_{[(m,p)]}\frac{\kappa(c(p))}{|\operatorname{Aut}(m,p)|}
   =\frac{1}{|B|}\sum_{b\in B}\kappa(b)|M_b|.
$$

The factor on the left can be understood by presenting the groupoid with
all $(m,s(b))$. For a source twist $p$ and a prescribed component $a$ of an
arrow, the target component must be $a c(p)\sigma_B(a)^{-1}$. Adjusting a lift
of $a$ by an element of $U$ to reach the selected target twist gives a Lang
equation in $U$. The solutions form a torsor under $U^\sigma$. This explains
the denominator $|B|\,|U^\sigma|$ in a count with this presentation, including
when Frobenius permutes components. The statement takes the Lang and finiteness
conditions as hypotheses and does not identify the action groupoid with a
stack of rational points.
