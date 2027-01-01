# A parabolic measure comparison at one representative

`ParabolicDisplacementStatement` is a derived measure calculation for
ordinary orbital integrals and induction as in Arthur, *A stable trace
formula I. General expansions*, §1, pp. 16–22, (1.4), (1.6) and (1.7).
It assumes `OrbitalIwasawaStatement` and `RadicalDisplacementStatement`.
The comparison precedes multiplication by a square root of a parabolic
modulus.

Let $M,G,U$ be locally compact second countable Hausdorff groups with
their Borel structures. Take a continuous homomorphism $j:M\to G$, a
measurable homomorphism $i:U\to G$, a measurable map $k:K\to G$ from
a measurable space, a Haar measure $du$ on $U$, and an s-finite
measure $dk$ on $K$. Assume for each $h\in M$ there is a topological
automorphism $\beta$ of $U$ satisfying
$i(\beta u)=j(h)^{-1}i(u)j(h)$.

At $x\in M$ and $j(x)\in G$ fix `QuotientMeasure` data with orbital
images $\mu$ and $\nu$. As in `OrbitalIwasawaStatement`, require
`WithImage` for measures $dm,dg$ finite on compact sets with included
centralizer measures $\sigma,\tau$. Suppose for finite nonnegative
$a,b$ that
$$
 ((h,u,z)\mapsto j(h)(i(u)k(z)))_*(dm\otimes du\otimes dk)=a\,dg,
 \qquad j_*\sigma=b\,\tau.
$$
Choose an automorphism $\alpha$ as above for $x$, with
`DisplacementVolume α J`. Thus $J>0$ restores Haar measure after the
map $u\mapsto\alpha(u)^{-1}u$.

Then the parabolic image satisfies
$$
 b\,((y,u,z)\mapsto k(z)^{-1}(j(y)i(u))k(z))_*
      (\mu\otimes du\otimes dk)=Ja\,\nu.
$$
In particular if $b>0$ the unnormalized comparison factor is $Ja/b$.
The hypotheses leave the Iwasawa identity, compatibility of the
centralizer measures and determination of $J$ to each application.
