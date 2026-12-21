# A relative density from two bilinear forms

`Langlands.Endoscopy.Tempered.RadicalDensityStatement` concerns finite-dimensional
spaces $P,V,U$ over a nonarchimedean local field $F$. Fix injections
$j:P\to U$ and $i:V\to U$ of vector spaces, a topology on $V$ and a point
$x\in V$. Let $\beta$ be a bilinear form on $U$ with radical $i(V)$.
Let $B_z$ be bilinear forms on $U$ for $z\in V$, continuous in $z$ on
each pair of arguments. Assume $j(P)$ is contained in every radical and
is the full radical at $x$. All forms are reflexive, meaning that vanishing
on an ordered pair implies vanishing on the reversed pair.

There is a continuous $w:V\to\mathbb R_{\ge 0}$ with $w(x)>0$. For any linear
automorphisms $A,S,T$ of $U,P,V$ respectively satisfying
$$
Aj=jS,\qquad Ai=iT,\qquad \beta(Aa,Ab)=\beta(a,b),\qquad
 B_{Tz}(Aa,Ab)=B_z(a,b)
$$
for all $z,a,b$, the same $w$ satisfies
$$
 |\det S|_F\,w(z)=|\det T|_F\,w(Tz).
$$
Here the normalized absolute values are given by additive Haar scaling.

This is a linear algebra criterion derived from determinants of forms on
quotients. It is designed for the continuous weight in
`WeightedOrbitConvergenceStatement` in the study of nilpotent orbital
integrals motivated by Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189.
