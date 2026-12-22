# Change of variables for the adjoint Weyl integral

`Langlands.Endoscopy.CoTempered.ReflectionAdjoint.weylAdjoint` proves
`WeylAdjointStatement`. It implements the change of variables in Arthur,
*The Endoscopic Classification of Representations* (2013), pp. 87–88, for the
compact model and the two quotient measures specified in `Geometry`. Only the
standard axioms `propext`, `Classical.choice` and `Quot.sound` are used.

## Translation on the Levi quotient

The private lemma `lintegral_translate` states: for a measurable
$F:G\to[0,\infty]$ with $F(mx)=F(x)$ for all $m\in M$,
$$\int_K\int_N F(w^{-1}nk)\,dn\,d\nu(k)=\int_K\int_N F(nk)\,dn\,d\nu(k).$$
From $G=PK$ and the Levi projection every $x\in G$ factors as $x=mnk$ with
$m\in M$, $n\in N$, $k\in K$. Let $c$ be `normalizedIwasawaCutoff` for the
open subgroup $K$ and $dm$, and let $A$ be `iwasawaCompactMass`. Since $w$
normalizes $M$, the function $x\mapsto F(w^{-1}x)$ is again left
$M$-invariant, so `lintegral_iwasawa_eq_normalizedCutoff` writes the left
side as $A\int_G c(x)F(w^{-1}x)\,d\nu(x)$. Left invariance of $\nu$ turns
this into $A\int_G c(wx)F(x)\,d\nu(x)$. The translated cutoff has Levi orbit
mass one:
$$\int_M c(wmy)\,dm=\int_M c\bigl((wmw^{-1})\,wy\bigr)\,dm
  =\int_M c(m\,wy)\,dm=1.$$
The middle equality is the invariance of $dm$ under conjugation by $w$
(`Geometry.preserves`). The last one is
`lintegral_normalizedIwasawaCutoff_mul_left`, which uses right invariance of
$dm$, compactness of $K$, closedness of $P$, continuity of the Levi
projection and the factorization. Then `lintegral_iwasawa_eq_mass`, applied to
$c(wx)F(x)$, gives
$$A\int_G c(wx)F(x)\,d\nu(x)=\int_K\int_M\int_N c(wmnk)F(mnk)\,dn\,dm\,d\nu(k).$$
Exchanging the $M$- and $N$-integrals (Tonelli), using $F(mnk)=F(nk)$ and the
orbit mass one gives the right side.

The private lemma `integral_translate` states: for a continuous left
$M$-invariant $F:G\to\mathbb C$, the Bochner integrals of $F(w^{-1}nk)$ and
of $F(nk)$ against $\nu|_K\otimes dn$ on $G\times N$ agree. Applying
`lintegral_translate` to $\varphi\circ F$ for every measurable
$\varphi:\mathbb C\to[0,\infty]$ shows that the pushforwards of
$\nu|_K\otimes dn$ under $(k,n)\mapsto F(w^{-1}nk)$ and $(k,n)\mapsto F(nk)$
are the same measure on $\mathbb C$. Both integrals are the integral of the
identity against this measure. No integrability hypothesis is needed here.

## Evaluation on sections

Fix a section $f$ for $\sigma$ and a section $g$ for $w\tau$, and put
$\Theta(x)=b(f(x),g(wx))$. The covariance of sections under $M$
(`eval_m`), the identity $wm=(wmw^{-1})w$, the reciprocal half moduli of
`Geometry` and the invariance of $b$ give $\Theta(mx)=\Theta(x)$ for
$m\in M$. A common open subgroup fixes both sections on the right
(`exists_open_fixed`). Hence $\Theta$ and $x\mapsto\Theta(w^{-1}x)$ are right
invariant under it, and $\Theta$ is continuous. Since $N$ is unimodular, the
half modulus is trivial on $N$, so sections are left $N$-invariant
(`eval_n`). For fixed $k$ this gives
$\Theta(w^{-1}nk)=b(f(w^{-1}nk),g(k))$ and $\Theta(nk)=b(f(k),g(wnk))$.

For $v\in V$ the functional $b(v,\cdot)$ is a smooth dual vector for one
action whenever the other action is smooth, because an open subgroup fixes $v$
and $b$ is invariant (`smooth_test`). For the first integral, Hermitian
symmetry writes $\Theta(w^{-1}nk)$ as $\overline{b(g(k),f(w^{-1}nk))}$. Here
$b(g(k),\cdot)$ is a smooth dual vector for $\sigma$, by smoothness of $\tau$
and the invariance of $b$ with the two actions exchanged. For the second
integral, $b(f(k),\cdot)$ is a smooth dual vector for $w\tau$, by smoothness
of $w\sigma$. The scalar integrals in `Lift.Realizes` and `ReverseIntegral`
are pulled back along the measure-preserving quotient maps from $N$
(`scalar_test`, with `Geometry.forward` and `Geometry.reverse`). This gives
integrability in $n$ and the values
$$\int_N\Theta(w^{-1}nk)\,dn=b(Jf(k),g(k)),\qquad
  \int_N\Theta(nk)\,dn=b(f(k),J'g(k)).$$

Compactness of $K$ and the right invariance under an open subgroup promote
this fiberwise integrability to integrability on $K\times N$
(`integrable_iwasawaCoordinates`). Fubini turns the identity of
`integral_translate` for $\Theta$ into the equality of the two compact
pairings `cross`.
