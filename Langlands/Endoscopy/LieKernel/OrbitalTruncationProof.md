# Extension of orbital Fourier densities by group truncation

`OrbitalTruncation.reduction` proves `OrbitalTruncationReductionStatement`.
It assumes `CartanTruncationStatement`, `AdjointOverlapStatement` and
`LieTrace.OrbitalHoweStatement`. The argument is an internal reduction using
these estimates. It uses the given pairing and the measures of the kernel.
The function `Kernel.iHat` plays no role.

Write $V$ for the Lie algebra. Let $x$ be regular, let $T=G_x$, and write $\delta$ for the Lie discriminant
factor at $x$. We write $gy$ for the adjoint action. Fix a Schwartz–Bruhat
function $f$ and a nonzero $a$ whose powers tend to zero. With the clopen
sets supplied by the overlap hypothesis put

$$
f_n=1_{E_n}f,\qquad \varphi_n=\widehat{f_n}.
$$

## Uniformity at the regular point

By `Kernel.converges` the orbital integrals are linear forms, including
their zero extensions, as in `LieTrace.ImageReduction.row`. Restrict the
variable $y$ to a compact neighborhood of $x$. The Fourier transforms of all
functions supported in the fixed compact topological support of $f$ have a
common open group of additive periods. The Howe hypothesis thus gives a
finite-dimensional image for the map
$h\mapsto (y\mapsto J(y,\widehat h))$ on this space of functions, by
`LieTrace.ColumnSpan.finite_image`. Each image function is locally constant
at $x$ by `Kernel.J_eventually`, using the regular Cartan compactness lemma,
the equality of tori along the regular Cartan and the local slice.
Intersect the neighborhoods for finitely many generators. By linearity this
gives a single neighborhood on which $J(y,\varphi_n)=J(x,\varphi_n)$ for
every $n$.

The sets $a^n\operatorname{supp}\varphi_n$ all lie in a fixed compact $B$.
Indeed, the powers of $a$ together with zero form a compact set. Continuity
of scalar multiplication and uniform local constancy of $f$ give a
neighborhood of zero all of whose $a^n$-multiples are periods of $f$.
Intersect it with the neighborhood in the overlap hypothesis. For $v$ in
this intersection, translation by $a^nv$ leaves $f_n$ unchanged. Translating
the Fourier integral shows that $\varphi_n(y)\ne 0$ forces the pairing
character at $(v,a^ny)$ to equal one. Now use the compact bound for the
annihilator of a neighborhood in `IsSelfDualBicharacter.big`.

## Torus fibers and the quotient measure

Take a compact open neighborhood $U$ of $x$ small enough for the uniformity
just proved, for the Cartan truncation hypothesis, and for `nearby`.
For the last condition use the local slice to write $y=bv$, with $v$ in
the Cartan of $x$ near $x$. Then $v$ is regular with torus $T$ and factor
$\delta$. The Cartan compactness lemma allows $b$ to be chosen in one
compact set by absorbing an element of $T$ on its right.
For each fixed test $\varphi$, the same lemma applied to its compact support
bounds representatives $c$ modulo $T$ for which
$\varphi(c^{-1}v)\ne0$. In this application invert the representatives
from the compactness lemma. Combine the two compact sets into $C$.

For a group cutoff $D$ with centralizer mass $m$ and relative error
$\epsilon$ on $C$, left translate the group variable by $b$. The compatible
quotient measure $d\nu$ for $x$ gives

$$
\int_D \varphi(g^{-1}y)\,dg
= \int_{T\backslash G} dt\{t:btc\in D\}\,\varphi(c^{-1}v)\,d\nu(c).
$$

Here the group integrand extended by zero is continuous with compact support.
By conjugation invariance and transport of coherent quotient measures for
equal tori, $J(y,\varphi)$ is $\delta$ times the integral on the right
without the torus mass. The error after multiplying the group integral by
$\delta$ and subtracting $mJ(y,\varphi)$ is bounded by $\epsilon m R$,
where $R$ is the product of $|\delta|$, a bound for $|\varphi|$ and the
measure of the projection of $C$ in $T\backslash G$. This bound is uniform
in $y\in U$. Both $C$ and $R$ may depend on $n$ for $\varphi=\varphi_n$.

## Fourier transposition and decay

Integrate the comparison over $U$ and interchange integrals on $U\times D$.
For fixed $g$, Fubini on the product of $U$ and the support bound of $f_n$
gives

$$
I_n(g)=\int_U\varphi_n(g^{-1}y)\,dy
      =\int_V\widehat{1_U}(gz) f_n(z)\,dz.
$$

This uses invariance and symmetry of the pairing to replace
$\langle z,g^{-1}y\rangle$ by $\langle y,gz\rangle$, with the positive-sign
transform on both sides. Let $L$ be the union of the
topological supports of $f$ and $\widehat{1_U}$. The last integrand vanishes
outside $L\cap E_n\cap g^{-1}L$ and has a bound independent of $g,n$.
For the compact open subgroup $K$ from Cartan truncation, adjoint overlap
therefore gives

$$
 dg(KgK) |I_n(g)|\leq C_1\rho^n,\qquad 0<\rho<1.
$$

If $I_n(g)\ne0$, some $y\in U$ has $a^ng^{-1}y\in B$.
Truncation covers all such $g\in D$ by at most $A(n+1)^dm$ double cosets.
The sum of their indicators weighted by $C_1\rho^n$ divided by each coset's
positive finite measure dominates $1_D|I_n|$. Integrating and cancelling
$m$ in the comparison yields

$$
\operatorname{vol}(U)|J(x,\varphi_n)|
\leq |\delta| A(n+1)^d C_1\rho^n + \epsilon R\operatorname{vol}(U).
$$

For fixed $n$ let $\epsilon$ tend to zero. Since $U$ has positive volume,
the polynomial times geometric bound gives $J(x,\varphi_n)\to0$.

Finally $f-f_n$ is supported in the regular locus, so its Fourier orbital
integral equals its integral against the given density $\theta$. The left
side tends to $J(x,\widehat f)$ by linearity. The functions $(f-f_n)\theta$
converge almost everywhere to $f\theta$ and are dominated in norm by
$|f\theta|$, integrable by local integrability and compact support. Dominated
convergence proves the asserted identity for $f$.
