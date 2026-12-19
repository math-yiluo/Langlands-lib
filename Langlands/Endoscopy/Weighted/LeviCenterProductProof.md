# Every component of the fixed Levi centre meets the fixed ambient centre

`Langlands.Endoscopy.Weighted.leviCenterProduct` proves
[`LeviCenterProductStatement`](LeviCenterProduct.md). Write $Y=H.Y$ and
$\Delta=H.\mathrm{simple}$. For $J\subseteq\Delta$, let $U_J$ be the
characters $t:Y\to\mathbb C^\times$ fixed by $\Gamma$ and trivial on the
simple coroots $c_j$ for $j\in J$. The given surjection $\pi:D.Y\to Y$
induces $p(t)=t\circ\pi$. We prove that $R=p(U_J)$ and $S=p(U_\Delta)$
are cut out by integral characters, that $S\le R$, and that $R=S R^0$.

## Integral equations

In `fixedCenter_kernel` take $A=\bigcap_{v\in U_J}\ker v$ in $Y$.
Every point of $R$ kills $\pi^{-1}A$. Conversely, a character killing
$\pi^{-1}A$ kills $\ker\pi$, so `MonoidHom.liftOfSurjective` factors it
through a character $u$ of $Y$. Surjectivity of $\pi$ shows that $u$ kills
$A$. This suffices because $A$ contains each $c_j$ for $j\in J$ and
each $a_\gamma y-y$, where $a_\gamma$ is the coweight map used by
[`dualAction`](../DualTorus.md). Thus $u\in U_J$. This gives the required
`latticeAnnihilator` for either choice of simple indices. The inclusion
$U_\Delta\le U_J$ gives $S\le R$.

## An invariant additive extension

For $t\in U_J$ prescribe $b_i=\log(t(c_i))$ using the principal logarithm
for every $i\in\Delta$. In particular $b_j=0$ on $J$. The integral linear
combination map on the simple coroots is injective by
`H.base.linearIndepOn_coroot`. Since the additive group of $\mathbb C$ is
divisible, `Module.Baer.of_divisible` gives the extension property along
this injection. Applying it to the linear combination map on the $b_i$
gives $g:Y\to\mathbb C$ with $g(c_i)=b_i$ in `extend_simple`. This works
even for a nonsaturated coroot lattice.

`invariant_log` takes the average
$$
f(y)=\frac{1}{|\Gamma|}\sum_{\gamma\in\Gamma} g(a_\gamma y).
$$
The coweight maps satisfy $a_\gamma a_\sigma=a_{\sigma\gamma}$, so left
multiplication by $\sigma$ reindexes the sum for $f(a_\sigma y)$. Each
$a_\gamma c_i$ is again simple, with index given by the inverse permutation.
Since $t$ is fixed, $t(a_\gamma c_i)=t(c_i)$ and the chosen logarithms agree.
Hence $f(c_i)=b_i$. This argument uses the permutation of all simple coroots
and needs only $J\subseteq\Delta$ from the conditions on $J$.

## The connected factor

In `match_simple` put $F_z(y)=\exp(z f(y))$ for $z\in\mathbb C$.
Invariance and vanishing on the Levi coroots give $F_z\in U_J$. For every
$x\in D.Y$ the coordinate $p(F_z)(x)=\exp(z f(\pi x))$ is continuous in $z$.
In `family_mem_neutral` the embedding $\mathbb C^\times\hookrightarrow\mathbb C$
and the evaluation topology of [`dualNeutral`](DualCenterCoordinates.md)
therefore give continuity into $R$. The image of the complex plane is
preconnected and contains $p(F_0)=1$, so $p(F_1)\in R^0$.

On every simple coroot $F_1$ agrees with $t$, so the fixed character
$t/F_1$ belongs to $U_\Delta$. Thus $p(t)=p(t/F_1)p(F_1)\in S R^0$.
Both factors lie in $R$, which proves the reverse inclusion as well.

This is the simultaneous fixed-point calculation used in J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §6.3, pp. 163, 165–166 and 169,
in particular the product on p. 166 referring to §1.6 (2), p. 110
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
