# Proof of the inverse correction formula

The theorem `inversion` proves `InversionStatement.{u}` for an arbitrary
universe `u`. The source is C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), II.3.2,
proof of existence, printed p. 281: formula (4) and the paragraph after
it. The source ID is `moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`;
printed p. 281 is PDF page 309.

## Normalization

The parameter is $\lambda=i\Lambda$ with $\Lambda$ in the real dual of
`a` $=\mathfrak a_{\tilde M}$. `correctionFamily a ρ b` evaluates
`rootCorrection` at $\Lambda/2$, so its factor for a distinct positive
restricted root $\alpha$ is $\exp(\tfrac i2\Lambda(\rho(\alpha))\log b(\alpha))$.
The chamber denominators $\theta_P$ use the Euclidean covolumes of
`GMFamily.theta`. The number of a family is the limit at $0$ of its chamber
sum along the parameters where no denominator vanishes (`familyZeroValue`).
The coefficients $d_{\tilde M}^{\tilde R}(\tilde L,\tilde K)$ of Arthur's
descent and splitting formulas are the Euclidean Jacobians `dCoeff`. The
sign is $(-1)^{a_{\tilde M}-a_{\tilde L}}$ with
$a_{\tilde M}=\dim a$ and $a_{\tilde L}=\dim L$. The ambient root set `R`
is that of the upper end $\tilde R$ of the interval, so the right side is
one exactly when `a = centralSpace R`, that is when $\tilde R=\tilde M$.
The logarithms $\log b(\alpha)$ are arbitrary real numbers. The hypothesis
that $\rho(\alpha)$ is parallel to every nonzero restricted root $\alpha$
is used only to show that the root products are $(G,M)$-families.

## Route

Mœglin and Waldspurger set $r'_P(\lambda)=r_P(-\lambda)=r_P(\lambda)^{-1}$.
The first equality gives
$r'^{\tilde L}_{\tilde M}=(-1)^{a_{\tilde M}-a_{\tilde L}}r^{\tilde L}_{\tilde M}$.
A standard product formula identifies the left side of (4) with the number
of the product family $r'r$. This family is constant with value one, so its
number is the right side of (4). The Lean proof follows this route. It
proves the product formula as `CorrectionMatrix.correction_mul`. The proof
uses Arthur's descent formula (*An introduction to the trace formula*,
2005, Lemma 17.5; the Library's `descentFormula`) and his alternate
splitting formula (Lemma 17.6; the Library's
`alternateSplitting_of_offWalls`).

`inversion` rewrites the right side as the number of the constant family
one by `constant_number`. It replaces that family by the product of the
families for $-\rho$ and $\rho$, using `inverse_product`, and expands this
product by `correction_mul` with first factor $-\rho$. The vectors
$-\rho(\alpha)$ are again parallel to the roots (`opposite_lines`).
Finally `sign_number` matches each term of the sum with the corresponding
term of `InversionStatement`.

## Root products are families

Every factor is the exponential of an affine function of $\Lambda$, so
each product is smooth (`smooth_product`). Let two chambers be adjacent
along $v$ and let $\Lambda(v)=0$. A restricted root of the first chamber
that is not one of the second is the restriction of a root $\beta$ that
changes sign. By adjacency this restriction is a multiple of $v$. Its
coefficient $\rho(\alpha)$ is a multiple of $\alpha$, hence of $v$, and the
factor is one (`on_wall`). Both products therefore equal the product over
the common restricted roots, which proves `isFamily_product`.

`regular_limit` takes the limit supplied by Arthur's smooth extension
lemma (`exists_tendsto_cM`). The regular parameters are dense
(`dense_weightRegular`), so this limit is `familyZeroValue`.

## Levi numbers through faces

Let $Q$ be a face with Levi space $L$. By `face_roots` the roots of the
Levi component of $Q$ are exactly the roots vanishing on $L$, so
`leviCorrection R a L r` is the number of $r$ for these roots. For a
chamber $S$ of these roots the restricted roots of $Q$ and of $S$ are
disjoint: a point of the face is positive on the first and zero on the
second. Hence $r_{Q\cup S}=r_Qr_S$ (`split_product`), and the face sum
`cQM R a r Q` is $r_Q$ times the chamber sum for the Levi roots. The factor
$r_Q$ tends to one, so `face_limit` gives the limit
`leviCorrection R a L r` of the face sum along the regular parameters of
the Levi roots. The limit depends only on $L$.

## Dilation and the rank sign

By the chamber basis theorem every chamber has
$k=\dim a-\dim\mathfrak a_{\tilde R}$ simple roots (`rank_eq`), so
$\theta_P(s\Lambda)=s^k\theta_P(\Lambda)$ for real $s$ (`theta_scale`). If
$d_P(\Lambda)=c_P(s\Lambda)$ with $s\neq0$, the chamber sum of $d$ at
$\Lambda$ is $s^k$ times that of $c$ at $s\Lambda$. Dilation by $s$
preserves the regular parameters, and `scale_number` gives
$d_{\tilde M}=s^kc_{\tilde M}$.

Negating the coefficients replaces $\Lambda$ by $-\Lambda$ in every factor.
`sign_number` applies `scale_number` with $s=-1$ to the roots vanishing on
$L$. Their common kernel is $L$, so the exponent is $\dim a-\dim L$. The
same factorwise identity shows that the products for $-\rho$ and $\rho$
multiply to the constant family one (`inverse_product`).

`constant_number` computes the number of that family. If
$a=\mathfrak a_{\tilde R}$, the only chamber has empty positive set,
denominator one and value one. Otherwise $k>0$, and `scale_number` with
$s=2$ gives $z=2^kz$ for the number $z$, so $z=0$.

## The product formula

`induced_number` computes the number of the family induced on $L$. It
chooses a transverse offset $\xi$ in the orthogonal complement of $L$ in
$a$: for each $K$ in $\mathcal L(\tilde M)$, $\xi\in L+K$ implies $L+K=a$
(`WeightProjection.exists_transverseOffset`). The descent formula, applied
to the Levi spaces $L\subseteq a$, gives for $\Lambda$ off finitely many
hyperplanes of the dual of $L$

$$
r_{\tilde L}(\Lambda)=\sum_K d(L,K)\,r_{\tilde M}^{Q_K}(\Lambda_a).
$$

Here $r_{\tilde L}(\Lambda)$ is the chamber sum of the induced family,
$\Lambda_a$ is the extension of $\Lambda$ to $a$ through the orthogonal
projection (`extendParam`) and $Q_K$ is the face chosen by $\xi$. The
coefficient `dDescent` of the descent formula is the same `measureFactor`
as `dCoeff R a L K`. Its regularity hypothesis follows from
`WeightProjection.faceSpace_posSet_eq_of_descent`. For $d(L,K)\neq0$,
`WeightProjection.exists_descentPoint` gives a point $p$ of $a$ with
$p-\xi\in L$ whose positive set is $Q_K$ and whose face has Levi space
$K$. In particular $p\in K$, hence $\xi\in L+K$ and $L+K=a$. A root vanishing on $K$ but not on $a$
therefore does not vanish on $L$. Hence parameters off the root walls of
$L$ extend to regular parameters for the face sum of $Q_K$
(`extend_regular`). The parameters off these walls and off the finite set
of the descent formula are dense (`dense_regular`). Passing to the limit
with `face_limit` gives

$$
r_{\tilde L}^{\tilde R}=\sum_K d(L,K)\,r_{\tilde M}^{\tilde K}.
$$

`split_numbers` fixes a regular displacement (`SplittingFaces.nonempty`).
For two root products, `alternateSplitting_of_offWalls` writes the chamber
sum of their product off the root walls as the double sum of
$d(L,K)$ times two face sums. `SplittingFaces.faces` shows that the two
faces of each term with $d(L,K)\neq0$ have Levi spaces $L$ and $K$.
Parameters off the root walls of $a$ are regular for every Levi root set,
and `face_limit` gives

$$
(r'r)_{\tilde M}=\sum_{L,K} d(L,K)\,r'^{\tilde L}_{\tilde M}\,r^{\tilde K}_{\tilde M}.
$$

Substituting the formula of `induced_number` for the inner sum over $K$
gives `CorrectionMatrix.correction_mul`:

$$
(r'r)_{\tilde M}=\sum_{L}r'^{\tilde L}_{\tilde M}\,r_{\tilde L}^{\tilde R}.
$$
