# A common cutoff and uniform compact support

`orbitCentralCut` proves `OrbitCentralCut` for a source space $X$ over a
nonarchimedean local field $F$ of characteristic zero. Let $G$ be its
group of rational points, $Z$ the center of $G$ and $A=Z^\alpha$ the
fixed center. The source character $\omega$ is assumed unitary and
trivial on $A$ (`AdmissibleCharacter`).

For a compact $K\subseteq G$ and locally constant compactly supported
tests $h,f$, one compact subset of $G/A$ contains the support of

$$
 \mathbf 1_{KZ}(g)\,H(gA),\qquad
 H(gA)=\int_G \overline{f(y)}\,\omega(g)\,
 C_h(g^{-1}y\alpha(g))\,dy
$$

for every ordinary Fourier datum and orbit. Here $C_h$ is `orbitCharacter`,
the normalized integral on that orbit, with the summation factor
`sourceWeight` left outside. The measure $dy$ is the ambient Haar measure
of $X$. Each truncated function is integrable for the same quotient
measure described below.

The model is J.-L. Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §§3.1–3.2, pp. 48–49
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
There the cutoff is compact modulo the split center, the outer integral
uses the twisted split center, and convergence after expanding the second
test follows from Schwartz decay. This internal variant uses the full
rational center and its fixed subgroup. For compact tests the valuation
argument below gives a uniform support bound in the moving directions.

## Central representatives

Write $p$ for the projection to the discrete rational valuation image.
Choose a split component $i:T\to X.G$ of the algebraic group and let $B$
be `C0 T i`, the image of the cocharacters of $T$ evaluated at the chosen
uniformizer. This subgroup is central. Since $\alpha\circ i$ is again a
central split torus, it factors through $i$. Naturality of uniformizer
evaluation then gives $\alpha(B)\subseteq B$. The restriction of rational
characters to the split component has finite-index image. Hence
`bijOn_C0_splitValuationImage` gives injectivity of $p$ on $B$.

Every element of $Z$ is a product of an element in a fixed compact set
and an element of $i(T(F))$, by `exists_isCompact_rationalSplitCenter_remainder`.
Every element of $i(T(F))$ has the valuation of some element of $B$. The
quotient of these two elements lies in $Z\cap\ker p$, which is compact
by `isCompact_rationalCommonNormKernel_inf_center`. Absorbing this compact
factor into the first one gives $Z\subseteq DB$ for a compact set $D$.

## Finitely many translates

The map $d(g)=p(g^{-1}\alpha(g))$ is continuous by continuity of $p$,
inversion, multiplication and $\alpha$. It is a homomorphism because
$p$ has commutative target. For $a,b\in B$ with $d(a)=d(b)$, put
$u=a^{-1}b$. Both $u^{-1}\alpha(u)$ and the identity belong to $B$ and
have the same valuation. Injectivity gives $u\in A$. Thus $d$ determines
the class of an element of $B$ in $G/A$.

Fix a compact $K\subset G$ and a pair of tests. `orbitHeightSupport`
gives a finite set $E$ containing $d(g)$ whenever the inner integral is
nonzero, uniformly in the Fourier data and orbit. If the cutoff is also
nonzero, write $g=ra$ with $r\in KD$ and $a\in B$. Then
$d(a)\in d(KD)^{-1}E$, a finite set since $KD$ is compact and the target
is discrete. Choose one lift in $B$ for each value attained there and
use the identity for any unattained values. The image in $G/A$ of
$KD$ times these finitely many representatives is compact and contains
the support of every indicated truncated coefficient.

## Measure and exhaustion

The fixed center is the intersection of the closed center with the
stabilizer of the identity under continuous twisted conjugation. Its
Haar measure is right invariant by commutativity, and the ambient Haar
measure is right invariant by reductive unimodularity. The compatible
measure existence theorem gives a measure on $A\backslash G$. Its pushforward
under inversion to $G/A$ is finite on compact sets, since inversion is
a homeomorphism and the left quotient measure is regular. The intermediate
quotient of the fixed center by itself is a singleton.

The map sending $q$ to the class of `q.out` in $G/Z$ pulls back to the
quotient map $G\to G/Z$ since $A\subseteq Z$. Thus it is continuous.
The cutoff region $R$ is closed as the preimage of the compact image of
$K$ in the Hausdorff space $G/Z$. By `orbitSectionPairing`, $H$ agrees
pointwise with a continuous coefficient on $G/A$. It is integrable on
the compact bound $C$ just proved. The truncated function equals
$\mathbf 1_{R\cap C}H$ everywhere, so it is integrable.

Finally take a compact exhaustion of $G$ and use its term of index
$\max(x,0)$ for $x\in\mathbb Z$. Images of the interiors under the open
quotient map to $G/A$ cover that quotient. A compact set transferred from
$A\backslash G$ by inversion has a finite subcover. Monotonicity then gives
eventual equality to one uniformly on that compact set along every
translated integer ray $x+n$. This construction gives no asymptotic
expansion of the integrals.
