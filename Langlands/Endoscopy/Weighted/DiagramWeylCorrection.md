# Matching the two Frobenius corrections on reference tori

Waldspurger's construction of an unramified diagram uses two Weyl
elements in §5.9(ii), pp. 69–70 of the 15 May 2006 manuscript of
*L’endoscopie tordue n’est pas si tordue*. This is the diagram at the
start of §5.4, pp. 151–152 of *À propos du lemme fondamental pondéré
tordu*. The calculation here takes the two Weyl compatibilities as
input and seeks the integral conjugator.

Use geometric points over the separable closure of a characteristic-zero
nonarchimedean local field $F$. Let $v:C\to G$ be a rational group map
and $R\subset C$, $T\subset G$ maximal tori with $v(R)\subset T$.
Let $j:U\to H$ be a rational homomorphism from a commutative group
scheme. In the application $C$ is the simply connected derived cover
of the neutral pinned fixed group and $U$ the endoscopic reference
torus. Write $q:T\to U$ for a homomorphism on geometric points and
$\sigma$ for `diagramFrobenius F`.

`diagramFixedWeyl` consists of actions on $T$ induced by the images
under $v$ of elements of $N_C(R)$. In addition to $v(R)\subset T$,
`DiagramWeylComparison` requires an action $w_1$ in this set such that
$\sigma(q(x))=q(w_1(\sigma x))$. It also requires that for every $y$
normalizing the image of $j$ there is an action $w_2$ in the same set
with $\operatorname{Int}(y)j q=j q w_2$.

Suppose $C$ is connected reductive with reductive model $L$ in which
$R$ has an intersected model. For $h$ with $y=\sigma(h)h^{-1}$
normalizing the image of $j$, the relevant action is $w_2^{-1}w_1$.
`DiagramWeylCorrectionStatement` gives
$a\in L(\mathcal O_{F^{\mathrm{nr}}})$ such that for $g=v(a)$,
$n=g\sigma(g)^{-1}$ normalizes $T$ and
\[
 \sigma(j(q(x)))=\operatorname{Int}(y) j(q(\operatorname{Int}(n)(\sigma x)))
 \qquad (x\in T(F^{\mathrm{sep}})).
\]
This is the Frobenius identity used in descending the quotient map.
