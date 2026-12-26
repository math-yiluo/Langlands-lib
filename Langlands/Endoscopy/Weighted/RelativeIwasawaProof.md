# Relative heights from rational Iwasawa data: proof

The theorem `relativeIwasawa` proves
[RelativeIwasawaStatement](RelativeIwasawa.md), the criterion for the height
hypotheses of [parabolic descent](RelativeParabolic.md) in the relative
setting of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5, pp. 194–195, with the two compact subgroups
separated as in Arthur, *The local behaviour of weighted orbital integrals*,
§6, (6.1)–(6.2), pp. 250–252. The proof uses three results of the Library:

- `CentralProjection.iwasawaVertices`
  ([IwasawaVerticesStatement](CentralProjection/IwasawaVertices.md)), only its
  first component: on an Iwasawa factorization the vertex `A.raw` is $\pi$ of
  minus the logarithmic height of the Levi projection;
- `localHeight_map` ([CentralizerHeightSide](CentralizerHeightSide.md)):
  the logarithmic height of $r_M(m)$ at a character $\chi$ is the logarithmic
  height of $m$ at the restriction of $\chi$ along $r_M$;
- `compactSubgroup_le_rationalCommonNormKernel`: a compact subgroup of the
  rational points lies in the common kernel of the absolute values of all
  rational characters.

It also uses the lemmas `height_eq`, `height_mul`, `height_right` and
`leviHeight_mul` of [twisted heights](TwistedHeight.md), and
`rationalNormLogarithm_ker`.

Notation. $C$ is the ambient twisted height datum with Levi $M$, chamber
roots $R'$ and space $b$; $K_P(g)$ = `C.height g P`. The inner group $D$ has
the Iwasawa family $A$ with Levi $M_D$, parabolics $A.\mathrm{par}(S)$, Levi
projections $\mathrm{pr}_S$ and compact open $A.K$; $j:D\to G(F)$,
$r_M:M_D\to M$, and $\pi$ is the linear map from the duals of the rational
characters of $M_D$ to $a$. For $m\in M_D(F)$ let $\lambda(m)$ be its
logarithmic height, the functional $\chi\mapsto\log|\chi(m)|$ (the `toAdd`
of `localHeight`), and $H_S(x)$ = `ordinaryHeight A π x S`.

## The ordinary height

The module proves three private lemmas.

- `ordinaryHeight_factor`: for a chamber $S$, $p\in A.\mathrm{par}(S)$ and
  $k\in A.K$, $H_S(pk)=\pi\lambda(\mathrm{pr}_S\,p)$. The first component of
  `iwasawaVertices`, applied with the volume measure of the inner product
  space $a$ (with its Borel structure) and the trivial subgroup, gives
  $A.\mathrm{raw}(pk)(S)=\pi(-\lambda(\mathrm{pr}_S\,p))$, and on chambers
  `ordinaryHeight` is $-A.\mathrm{raw}$.
- `ordinaryHeight_mul`: for $p\in A.\mathrm{par}(S)$ and $x\in D$,
  $H_S(px)=\pi\lambda(\mathrm{pr}_S\,p)+H_S(x)$. Write $x=qk$ with
  $q\in A.\mathrm{par}(S)$, $k\in A.K$ (`A.factor`); then $px=(pq)k$, and
  $\mathrm{pr}_S$, $\lambda$ and $\pi$ are additive.
- `ordinaryHeight_right`: $H(xk)=H(x)$ for $k\in A.K$. On a chamber, with
  $x=qu$ as above, both sides equal $\pi\lambda(\mathrm{pr}_S\,q)$; away from
  the chambers both are zero.

## The relative pair

First, for $m\in M_D(F)$,
$$
\texttt{C.leviHeight}(r_M m)=\mathrm{pr}_b\,\pi\lambda(m).
$$
By `localHeight_map`, $\lambda(r_M m)$ is $\lambda(m)$ composed with the
restriction of characters along $r_M$, and the hypothesis on `C.project`
turns its image into $\mathrm{pr}_b\,\pi\lambda(m)$.

The pair has $K$ = `C.height`, $H$ = `ordinaryHeight A π`,
$M=\mathrm{incl}(M_D(F))$ and $\kappa=A.K$, so the four identities of the
statement hold by definition. Compactness of $\kappa$ is `A.compact`, right
invariance of $K$ under the ambient compact open is `height_right`, that of
$H$ under $A.K$ is `ordinaryHeight_right`, and positivity is the hypothesis.
For the shift by $l=\mathrm{incl}(m)$ take $d=\pi\lambda(m)$. Since
$\mathrm{incl}(m)\in A.\mathrm{par}(S)$ with $\mathrm{pr}_S$ equal to $m$
(`A.mem`, `A.retract`), `ordinaryHeight_mul` gives $H_S(lx)=d+H_S(x)$. On the
ambient side $j(l)=C.\mathrm{embedM}(r_M m)$ by hypothesis, and `height_mul`
with the trivial compact factor gives
$K_P(j(l)g)=\texttt{C.leviHeight}(r_M m)+K_P(g)=\mathrm{pr}_b d+K_P(g)$.

## The face identities

Fix a chart satisfying `RelativeIwasawaFace` for the coarse datum $T$ at
$Q$, with Levi map $\psi$ and compact subgroup $K_N$ of $N$. Let
$c$ = `faceSpace R' b Q` and $\pi_c$ its orthogonal projection. Three more
private lemmas are used.

- `project_coarse`: for a chamber $P\supseteq Q$ of $R'$ in $b$ and any $g$,
  $\pi_c K_P(g)$ is the coarse height $T_Q(g)$. Write
  $g=u\,C.\mathrm{embedM}(m)\,k$ (`C.factor`), so $K_P(g)$ is the Levi height
  of $m$. `CoarseIwasawa.radical` writes $u=z\,T.\mathrm{embedM}(l)$ with $z$
  in the coarse radical and $l$ of Levi height zero, and `CoarseIwasawa.levi`
  writes $C.\mathrm{embedM}(m)=T.\mathrm{embedM}(m')$ with coarse Levi height
  $\pi_c$ of that of $m$. So $T_Q(g)$ is the coarse Levi height of $lm'$.
- `height_translate`: for a coarse Levi point $l$ and $u$ in the coarse
  radical, $T_Q(T.\mathrm{embedM}(l)\,u\,g)$ is the Levi height of $l$ plus
  $T_Q(g)$. Factor $g=v\,T.\mathrm{embedM}(m)\,k$ and move
  $T.\mathrm{embedM}(l)$ past the radical, which it normalizes.
- `leviHeight_eq_zero`: the Levi height vanishes on the common norm kernel,
  which is the kernel of the logarithmic norm map
  (`rationalNormLogarithm_ker`).

The first part of `OnFace` is `level`. Fix $l\in N$, $n$ in the chart
radical and $x=i(l)n$.

*Inner height.* For a chamber $S\supseteq V$, `inside` gives
$p\in A.\mathrm{par}(S)$ with $p=i(l)\,n\,i(l)^{-1}$ and
$\mathrm{pr}_S\,p=1$. Then $x=p\,i(l)$, and `ordinaryHeight_mul` gives
$H_S(x)=H_S(i(l))$.

*Ambient height.* Let $P\supseteq Q$ be a chamber of $R'$ in $b$. By
`levi`, $j(x)=T.\mathrm{embedM}(\psi l)\,j(n)$, and $j(n)$ lies in the coarse
radical by `radical`. Hence
$j(x)=\bigl(T.\mathrm{embedM}(\psi l)\,j(n)\,T.\mathrm{embedM}(\psi l)^{-1}\bigr)\,T.\mathrm{embedM}(\psi l)$
with the first factor in the coarse radical, which the coarse Levi
normalizes. By `project_coarse` and `height_eq`, $\pi_c K_P(j(x))$ is the
coarse Levi height of $\psi(l)$. For any $g$, `project_coarse` and
`height_translate` give
$\pi_c K_P(j(x)g)=T_Q(j(x)g)=\pi_c K_P(j(x))+\pi_c K_P(g)$.

*Comparison.* Let $S\supseteq V$ be a chamber of $R$ in $a$. By the inner
height step, $\pi_c H_S(x)=\pi_c H_S(i(l))$. The hypothesis `factor` writes
$i(l)=p\,\mathrm{incl}(m)\,i(k)$ with $\mathrm{pr}_S\,p=1$, $p=i(r)$,
$\psi(r)$ in the common norm kernel and $k\in K_N$; then $i(k)\in A.K$ by
`small`. `ordinaryHeight_factor` for $p\,\mathrm{incl}(m)$, whose projection
is $m$, gives $H_S(i(l))=\pi\lambda(m)$. On the ambient side,
`CoarseIwasawa.levi` gives $m'$ with
$C.\mathrm{embedM}(r_M m)=T.\mathrm{embedM}(m')$ and coarse Levi height
$\pi_c$ of `C.leviHeight` $(r_M m)$. Applying $j$ to the factorization, with
`levi` and the hypothesis on $j\circ\mathrm{incl}$, and using injectivity of
$T.\mathrm{embedM}$, gives $\psi(l)=\psi(r)\,m'\,\psi(k)$. Since $\psi$ is
continuous, $\psi(K_N)$ is a compact subgroup, so $\psi(k)$ lies in the
common norm kernel by `compactSubgroup_le_rationalCommonNormKernel`. By
`leviHeight_eq_zero` the coarse Levi height of $\psi(l)$ is that of $m'$,
which is $\pi_c\,\mathrm{pr}_b\,\pi\lambda(m)=\pi_c\,\pi\lambda(m)$, since
$c\le b$ (`faceSpace_le`, `Submodule.starProjection_comp_starProjection_of_le`).
Together with the ambient height step this is
$\pi_c K_P(j(x))=\pi_c H_S(x)$.
