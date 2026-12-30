# Comparing unramified sections under a lift

`UnramifiedTransportStatement` combines Kaletha, *On L-embeddings and
double covers of tori over local fields*, Amer. J. Math. **148** (2026),
Fact 3.2.2 on p. 1241, Remarks 3.6.1(1) and 3.6.3(3) on pp. 1249–1250,
Definition 5.3.5 on p. 1265, Proposition 5.4.6(1) on p. 1267 and §5.5
on p. 1274 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).
The comparison of sections below is a consequence of these formulas.

Let $D,E$ be signed data on $S,T$ over a nonarchimedean local field,
with a common finite Galois splitting field $K$. Assume the double cover
and character laws for both, and a shared uniformizer at each symmetric
index as in `UnramifiedChiStatement`. Take a signed reduction $\pi$,
the unramified χ-data $\alpha,\beta$ on $D,E$, and continuous χ-data
$\chi$ on $D$ inflated from $\beta$. Thus for $x\in F_i^\times$,

$$
\chi_i(x)=\beta_{\pi i}(N_i x),\qquad N_i x=\prod_{\sigma\in A_i}\sigma(x)
\in F_{\pi i}^\times.
$$

For the field norm use representatives in the stabilizer of $\pi i$
for its cosets modulo the stabilizer of $i$, one per restriction to
$F_i$. Only this product expression and the indicated membership and
value are needed, so the statement allows arbitrary finite sets $A_i$
satisfying them. A continuous sign-preserving lift $g$ over $b:S(F)\to
T(F)$ and the character pullback formula are inputs. In detail, for the
genuine characters $\theta,\varphi,\psi$ attached to $\alpha,\beta,\chi$,
assume $\psi=\varphi\circ g$.

The statement forms the continuous ζ-data $\zeta=\chi/\alpha$.
Every conjugate of an absolute-value-one unit has absolute value one,
so $\zeta_i$ is trivial on these units. For symmetric $i$ it is trivial
also on the shared uniformizer, by the pair field restriction. Together
these generate $F_i^\times$. If $\pi i$ is asymmetric, so is $i$, and
both factors are trivial. Thus the only possible contribution is from
asymmetric $i$ over symmetric $\pi i$. For such an index it is
$(-1)^n$ when $|N_i x|=|p|^n$ for a shared uniformizer $p$ at $\pi i$.

The unique ordinary character $\xi$ for $\zeta$ satisfies $\xi^2=1$
and $\varphi(g(y))=\theta(y)\xi(p_D(y))$, where $p_D$ is the projection.
Given sections $s,t$ normalized by $\theta,\varphi$, respectively, the
assertion reads

$$
g(s(x))=\iota_E(\xi(x))\,t(b(x))
$$

with the unique sign lifting $\xi(x)$. Indeed the quotient of the two
lifts of $b(x)$ is a sign, detected by $\varphi$. Hence the sections
commute with the lift precisely when $\xi=1$. This holds in particular
when every index over a symmetric index is symmetric. The criterion
allows cancellation of contributions on the torus.
