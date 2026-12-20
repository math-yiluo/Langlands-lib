# The determinant on the moving quotient of the pinned torus

`Langlands.Endoscopy.SimultaneousTransfer.normDet` proves
[`NormDetStatement`](GeometricNorm.md). Let $F$ be a field of characteristic
zero and $K=\overline F$. In a geometric norm chart, let $T$ be the pinned
source torus, $a$ its automorphism and $D=da$ on $V=\operatorname{Lie}(T)$.
Put $b=1-D$ and $W=\ker b$. If a positive power of the geometric source
twist is inner, then the determinant of the endomorphism $\bar b$ of $V/W$
induced by $b$ is the image of a nonzero element of $F$. The proof produces
this element by casting an integer into $F$.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.4, p. 35, define $d(\theta^*)$ by taking the absolute value over $F$
of this determinant and use its square root in the transfer sum. The
simultaneous transfer map occurs in I.4.11(i), pp. 95–96
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The argument below supplies the algebraic justification for taking that
absolute value. It requires no topology on $F$.

## Finite order and nonvanishing

Write $i:T\to G$ for the inclusion and $\alpha$ for the geometric source
twist. The pinning square says that $\operatorname{Int}(e)\circ\alpha$
restricts to $a$. By induction, `translate_power` gives

$$
i\circ a^j=\operatorname{Int}(p_j)\circ\alpha^j\circ i,
\qquad p_0=1,\qquad p_{j+1}=e\alpha(p_j).
$$

Choose $n>0$ with $\alpha^n=\operatorname{Int}(t)$. Then $p_nt$ normalizes
$T$ and acts by $a^n$. The pinning supplies smoothness of $G$ and a closed
split torus. Thus `splitTorusWeylImageFinite` applies to this affine group
and gives finiteness of the normalizer image on the entire character
lattice. Some positive power of $p_nt$ acts trivially on all characters.
By `IsSplitTorus.characterAut_eq_one_iff` its torus action is the identity.
This proves finite order of $a$. Composition on dual-number points then gives
$D^m=1$ for some $m>0$.

If $\bar b$ kills the class of $x$, then $y=x-Dx$ lies in $W$, so $Dy=y$.
Induction gives $x-D^jx=jy$. At $j=m$ we get $my=0$, hence $y=0$ in
characteristic zero. Thus $x\in W$, and `movingDet_ne_zero` concludes from
the trivial kernel of $\bar b$ that its determinant is nonzero.

## Descent by an integral coefficient

Choose a splitting $c:T\simeq\mathbf G_m^I$ over $K$. Use the Lie basis
obtained by transporting the coordinate tangent vectors through $c^{-1}$.
For the coordinate cocharacters $y_j$ and projections $\chi_i$ of the
standard torus, `differential_charpoly` uses the integer matrix

$$
M_{ij}=\langle\chi_i, c\circ a\circ c^{-1}\circ y_j\rangle.
$$

Indeed `Lie.cocharacterTangent_single` identifies the $j$th coordinate
vector with the tangent of $y_j$ at $1+\varepsilon$. Naturality under
composition transports this tangent through the three maps.
`Lie.characterValue_cocharacterTangent_snd` reads the coefficient of
$\varepsilon$ in its $i$th coordinate as the indicated pairing cast into
$K$. Consequently $D$ has matrix $M$ over $K$, and the characteristic
polynomial of $b$ is the image of $p=\operatorname{charpoly}(1-M)\in\mathbb Z[X]$.

Let $r=\dim_K W$ and $s=\dim_K(V/W)$. The restriction of $b$ to $W$ is
zero. Applying `FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`
gives $\operatorname{charpoly}(b)=X^r\operatorname{charpoly}(\bar b)$.
Taking the coefficient of $X^r$ and using the constant term formula for
the determinant shows that

$$
\det(\bar b)=\operatorname{image}_K\bigl((-1)^s [X^r]p\bigr).
$$

Casting this integer first into $F$ and then into $K$ gives the same value.
Its nonvanishing over $K$ proves nonvanishing over $F$. This descends the
scalar without requiring the splitting or the chart to be Galois invariant.
