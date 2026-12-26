# Proof of the volume expansion of the correction family

`rootExpansion` proves `RootExpansionStatement` of the module
`Langlands.Stabilization.Local.Weighted.Expansions.RootExpansion`, in every
universe. This is the root calculation between formulas (4) and (5) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.3.2, printed pp. 281–282, where the coefficients
$r^{\tilde L}_{\tilde M}(\gamma,a)$ are expanded as sums of volumes times
products of logarithms. The source deduces this from Lemma 7.1 of
J. Arthur, *On a family of distributions obtained from Eisenstein series
II: Explicit formulas*, Amer. J. Math. 104 (1982); the proof below does not
use that lemma.

## Normalization

The statement is in the normalization of `correctionFamily`
(`Langlands.Stabilization.Local.Weighted.Correction`), which follows
II.1.5, printed p. 194: the factor of a restricted root $\alpha$ positive
for a chamber is evaluated at half the parameter,

$$
\exp\!\Big(\tfrac i2\,\Lambda(\rho(\alpha))\log b_\alpha\Big)
 = \exp\big(i\Lambda(\alpha)\,w_\alpha\big),\qquad
 \rho(\alpha)=q_\alpha\alpha,\quad
 w_\alpha=\frac{q_\alpha\log b_\alpha}{2}.
$$

The regular value `familyZeroValue` is the limit of
$c_M(\Lambda)=\sum_P c_P(\Lambda)\theta_P(\Lambda)^{-1}$ as $\Lambda\to0$
through the parameters where no $\theta_P$ vanishes. Let $T$ be the set of
all distinct nonzero restricted roots, **both signs included**, and
$n=\dim a-\dim\mathfrak a_G$ the relative rank. The proof shows

$$
\text{regular value}
 =\sum_{B\subset T,\ |B|=n}\mathrm{vol}(B)\prod_{\alpha\in B}w_\alpha,
\qquad
\mathrm{vol}(B)=\sqrt{\det(\langle\alpha,\beta\rangle)_{\alpha,\beta\in B}},
$$

with the inner product that also defines the denominators $\theta_P$.
The half in $w_\alpha$ is the half of the parameter; how this sum over
signed subsets compares with the printed sum is explained in
`RootExpansion.md`. Nothing is assumed of $q$ or $b$: the identity holds
for arbitrary real weights $w_\alpha$, so `Real.log` may be Lean's total
logarithm and no symmetry between $w_\alpha$ and $w_{-\alpha}$ is used.

## Products over labelled roots

Attach to each label $j$ of a finite set $s$ a root $v_j\in R$ and a real
weight $w_j$, and write $X_j$ for the orthogonal projection of $v_j$ to
the Levi space $a$. In each chamber $P$ take the product of
$\exp(i\Lambda(X_j)w_j)$ over the labels with $v_j$ positive for $P$. The
definition `terms` realizes this family as `correctionFamily a id base`,
giving a projected root $\alpha$ the base
$\exp(2\sum_{j:\,X_j=\alpha}w_j)$, so that labels with equal projections
still contribute separately (`eval_terms`, `chamber_terms`). Write
$N_a(s)$ for its regular value (`num`). By `induced_terms`, the family
induced from $a$ to a smaller Levi space $L$ is the same construction for
$L$: the roots are projected again, and a label whose root vanishes on $L$
contributes the factor one.

## The recurrence for the regular value

For a Levi space $L\in\mathcal L(a)$ let $R_L$ (`cut`) be the roots
vanishing on $L$. By `cut_properties` it is a root set for which $a$ is a
Levi space and whose central space is $L$. The Levi number
`leviCorrection R a L` of a family is its regular value for $R_L$.

*Product formula.* For a new label $i$, `mult` applies the product formula
`CorrectionMatrix.correction_mul` (module
`Langlands.Stabilization.Local.Weighted.Expansions.InversionProof`) to the
singleton family of $i$ and the family of $s$:
$N_a(s\cup\{i\})=\sum_{L}N^{R_L}_a(\{i\})\,N_L(s)$. If the root $v_i$
does not vanish on $L$, then $X_i$ is not a restricted root of $R_L$, the
first factor is the regular value of the constant family one, and by
`constant_number` it equals $1$ for $L=a$ and $0$ otherwise
(`cut_inactive`).

*Singletons vanish off rank one.* Let $X_i\neq0$. The square of the
singleton family is the family at the parameter $2\Lambda$, so by
`scale_number` its regular value is $2^n$ times the singleton value. The
product formula computes it a second time: only $L=a$ and
$L=\mathfrak a_G$ contribute, each with the singleton value
(`single_double`). Hence the singleton value is zero unless $n=1$
(`single_other`).

*Rank one.* If $n=1$, every projected root is a real multiple of $X_i$,
the vector $X_i$ is regular, and its chamber is the only one in which $v_i$
is positive. The unique simple root of that chamber is a positive multiple
of $X_i$, so by `thetaOf_smul` its denominator is $z/\|X_i\|$ with
$z=i\Lambda(X_i)$ (`rank_one_chamber`). Subtracting the constant family,
whose regular value is zero here, removes every other chamber, and
`single_one` evaluates

$$
\lim_{z\to0,\ z\neq0}\|X_i\|\,\frac{\exp(zw_i)-1}{z}=\|X_i\|\,w_i .
$$

*Insertion.* The hyperplane $H=a\cap X_i^{\perp}$ (`wall`) is a Levi space,
as one sees from a regular point of $H$ (`wall_levi`), and has codimension
one (`wall_dim`). If $v_i$ vanishes on $L$ then $L\le H$, and the relative
rank of $R_L$ in $a$ is $\dim a-\dim L$; so the rank-one case gives
$\|X_i\|w_i$ for $L=H$ and the previous step gives $0$ for $L<H$. With the
case $L=a$ above, `insertion` proves

$$
N_a(s\cup\{i\})=N_a(s)+\|X_i\|\,w_i\,N_H(s)\qquad(X_i\neq0),
$$

and `insert_zero` gives $N_a(s\cup\{i\})=N_a(s)$ when $X_i=0$.

## The same recurrence for the volume sum

Split the subsets of size $n$ of $s\cup\{i\}$ according to whether they
contain $i$ (`sum_insert`). For a subset containing $i$, `vol_insert`
puts the inserted vector first and applies
`gramVolume_sumElim_sub_starProjection` to the line $\mathbb R X_i$: the
Gram volume is $\|X_i\|$ times the Gram volume of the remaining vectors
with their components along $X_i$ removed, and these are exactly their
projections to $H$ (`wall_projection`). The remaining subset has size
$n-1$, the relative rank of $H$. If $X_i=0$, every subset containing $i$
is linearly dependent and has volume zero (`sum_insert_zero`, using
`gramVolume_ne_zero_iff`). For the empty label set both sides equal $1$ if
$a=\mathfrak a_G$ and $0$ otherwise: the empty Gram determinant is one, and
the constant family is handled by `constant_number`.

Induction on the label set, for all Levi spaces at once, proves
`expansion`: $N_a(s)$ equals the sum over the subsets $B\subset s$ of size
$n$ of the Gram volume of $(X_j)_{j\in B}$ times $\prod_{j\in B}w_j$.

## Specialization

`specialize` takes the labels to be the elements $\alpha$ of $T$ itself,
with a chosen root of $R$ projecting to $\alpha$ and the weight
$w_\alpha=q_\alpha\log(b_\alpha)/2$. In each chamber the labelled product
is then exactly the factor of `correctionFamily a (fun α => q α • α) b`
recalled above, so the two families have the same regular value, and
`gramVolume_subtype` identifies the Gram volume of the vectors in the
ambient space with the one computed in $a$. `rootExpansion` chooses the
roots and applies `specialize`.
