# Applying inversion to the corrected estimates

`correctionExpansion` proves `CorrectionExpansionStatement` in its full
universe generality (`CorrectionExpansionStatement.{u, v}`, with `u` the
universe of the field and `v` that of the Euclidean space). The source is
C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), `moeglin-waldspurger-2016-twisted-stabilization-1`.
The statement is the deduction, in the proof of existence in II.3.2,
printed p. 281, that the germ of $a\mapsto I^{\tilde G}_{\tilde M}(a\gamma,f)$
is equivalent to the sum (3). That deduction uses the row estimates
II.1.7(12), printed p. 203, the logarithmic estimate II.3.1(1), printed
p. 277, and the inversion formula II.3.2(4), printed p. 281.

## Normalization

The conventions are those of `CorrectionExpansionStatement`. The space $a$
is the split component of the initial Levi, and Levi spaces $L$ with
$L\le a$ are the split components of the larger Levis. For a Levi space $K$,
$R_K$ (the private `roots R K`) is the set of roots of $R$ that vanish on $K$.
The chamber family $r(t)$ is `correctionFamily` with coefficient vectors
$q_\alpha\alpha$ and bases
`perturbationBase` $=|\chi_\alpha(t)-\chi_\alpha(t)^{-1}|_F$ for the
residue-normalized absolute value. As in `correctionFamily`, the spectral
parameter is divided by two. The coefficient $r^L_a(t)$ is
`leviCorrection R a L (r t)`, the regular value of the family restricted to
$R_L$. The coefficient $r^K_L(t)$ in the row for $L$ is the regular value at
$L$ of the family induced from $a$ inside $R_K$. Equivalence is
`LogGerm.Equivalent S d`, the relation of II.3.1 on the admissible domains
cut out by the characters in $S$. The sign of (3) is
$(-1)^{\dim a-\dim L}$. The private definition `signed R a L r` is the
product of this sign and `leviCorrection R a L r`.

## Pointwise cancellation

Fix $t$ and write $f_K=f_K(t)$. The lemma `cancel_rows` shows

$$
\sum_{L\le a}(-1)^{\dim a-\dim L}r^L_a
  \sum_{K\le L}r^K_L f_K=f_a .
$$

Several facts about Levi spaces are needed first.

* `subsystem`: for $K$ in `leviSpaces R a`, $R_K$ is a root set, $a$ is a
  Levi space for $R_K$, and the common kernel `centralSpace` of $R_K$ is
  $K$. Here $K$ is the space of a face $Q$, $R_K$ equals the Levi roots of
  $Q$ by `CorrectionMatrix.face_roots`, and the face-space formula
  `faceSpace_posSet_eq` identifies the kernel.
* `super_levi`: a Levi space for a subset $T\subseteq R$ is a Levi space for
  $R$. Choose a regular point $p$ of $L$ for $R$ with `exists_regular_point`.
  Then $L$ is contained in the flat of $p$ for $R$, and that flat is
  contained in the flat of $p$ for $T$, which is contained in $L$ by
  `leviSpaceOf_le_of_mem`.
* `interval`: the Levi spaces of $R_K$ below $a$ are the Levi spaces $L$
  of $R$ below $a$ with $K\le L$. One inclusion uses `super_levi` and the
  fact that the kernel of $R_K$ lies in each of its Levi spaces. The other
  applies `subsystem` to $K$ as a Levi space below $L$.
* `row`: the Levi spaces of $R$ below $L$ are those below $a$ that lie in $L$.
* `nested`: for $K\le L$, the roots of $R_K$ vanishing on $L$ are the roots
  of $R_L$. Hence `leviCorrection` gives the same value for $R_K$ as for $R$.

By `row`, `interval` and `Finset.sum_comm`, the lemma `interchange` rewrites
the double sum over $K\le L\le a$ with $K$ outside. For fixed $K$,
`inversion` applies to $R_K$, the Levi space $a$, and the same root product
at $t$. Its hypothesis holds because each coefficient vector $q_\alpha\alpha$
is a multiple of $\alpha$. By `subsystem` its right side is
$\mathbf 1_{a=K}$. After `nested`, its left side is the coefficient of $f_K$:

$$
\sum_{K\le L\le a}(-1)^{\dim a-\dim L}r^L_a r^K_L=\mathbf 1_{K=a}.
$$

This is II.3.2(4). The sum over $K$ therefore reduces to the term $K=a$,
by `self_mem_leviSpaces`.

## Multiplying an equivalence by a coefficient

The lemma `multiply` shows that $u\simeq v$ implies
$(-1)^{\dim a-\dim L}r^L_a(t)u(t)\simeq(-1)^{\dim a-\dim L}r^L_a(t)v(t)$
for every $L$ in `leviSpaces R a`. Let $n=\dim a-\dim L$ and let $T$ be the
nonzero restricted roots of $R_L$ on $a$. Since the kernel of $R_L$ is $L$,
`rootExpansion` for $R_L$ gives

$$
(-1)^n r^L_a(t)=\sum_{B\subseteq T,\ |B|=n}(-1)^n\,
  \mathrm{vol}(B)\prod_{\alpha\in B}\frac{q_\alpha\log
  |\chi_\alpha(t)-\chi_\alpha(t)^{-1}|_F}{2},
$$

with $\mathrm{vol}(B)$ the `gramVolume` of $B$. These are the linear
combinations of products of logarithms recalled after (3) on p. 281. Every
$\alpha\in B$ is a nonzero restricted root of $R$, so $\chi_\alpha\in S$ by
hypothesis.

* `log_equiv`: multiplication by the one-factor `LogGerm.monomial` of a
  character in $S$ preserves equivalence. It applies `logError` to the
  difference of the two representatives. This replaces the saving exponent
  $r$ by $r/2$, which is II.3.1(1) for one logarithm.
* `prod_equiv`: by induction on $B$, multiplication by
  $\prod_{\alpha\in B}q_\alpha\log(\text{base}_\alpha)/2$ preserves
  equivalence. Each step combines `log_equiv` with `Equivalent.smul` by
  $q_\alpha/2$. Unfolding `perturbationBase` and `rootBase` identifies the
  logarithm with the monomial.
* `sum_equiv`: a finite sum of equivalences is an equivalence. Its proof
  uses `Equivalent.refl` and `Equivalent.add`, and the latter takes the
  minimum of the two exponents.

`multiply` follows by `sum_equiv` over the subsets $B$, applying
`prod_equiv` and then `Equivalent.smul` by the constant coefficient.

## The theorem

Let $g_L(t)=\sum_{K\le L}r^K_L(t)f_K(t)$ be the right side of the row
estimate for $L$. By `cancel_rows`,
$f_a=\sum_{L\le a}(-1)^{\dim a-\dim L}r^L_a\,g_L$ as functions of $t$. The
row hypothesis gives $g_L\simeq c_L$ by `Equivalent.symm`. Applying
`multiply` to each $L$ and `sum_equiv` over `leviSpaces R a` gives

$$
f_a\simeq\sum_{L\le a}(-1)^{\dim a-\dim L}r^L_a(t)c_L ,
$$

which is the conclusion of `CorrectionExpansionStatement`. Each row may
have its own positive exponent. A single exponent results because the sum
is finite.
