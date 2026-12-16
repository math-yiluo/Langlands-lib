# Perfect duality for the twisted compact elliptic torus

`Langlands.Endoscopy.Real.realEllipticPairing` proves
[`RealEllipticPairingStatement`](RealEllipticPairingStatement.md). For every
$m\geq 0$, the three normalization conditions determine a unique pairing.
It gives all continuous complex characters of the geometric group and,
in the other direction, all circle-valued characters of the dual Weil
cohomology group. Each character occurs exactly once.

## The normalized pairing

Write $D=\{\pm1\}^{m+1}$. The two coordinate maps are

$$
 a\colon D\times\mathbb Z^m\longrightarrow H^1_{\mathrm{Weil}},\qquad
 c\colon D\times(S^1)^m\longrightarrow H^1_{\mathrm{geom}}.
$$

Here $a$ is `normalClass`, bijective by
[`realEllipticDual`](RealEllipticDualProof.md), and $c$ is `comparison`,
bijective by [`realEllipticCohomology`](RealEllipticCohomologyProof.md).
The inverted coordinate contributes a sign on each side. The $m$ fixed
coordinates also contribute integral weights and circle entries.

Compose `fourier` with the inverse of $a$ to obtain $Q$. By
`fourier_comparison` its evaluation is the wave

$$
 Q(a(s,n))(c(z,u))=B(s,z)\prod_{i=1}^{m}u_i^{n_i},\qquad
 B(s,z)=\prod_{j\,\colon s_j=-1}z_j.
$$

By `normalized_iff` this formula gives all three conditions. Conversely,
`Normalized.fourier` identifies any normalized $P$ with $Q$ at every
$a(s,n)$, hence everywhere by surjectivity of $a$. The bijectivity of
`fourier` from [`realEllipticFourier`](RealEllipticFourierProof.md) now
gives the claimed bijection onto continuous characters with values in
$\mathbb C^\times$. In `wave_norm`, the sign factor has finite order as
the image of an element of $D$, so its norm is one. Every integer power
of a circle entry has norm one as well. The two coordinate maps are onto,
so this proves unitarity for every value of $P$.

## Recovering the geometric class

Given $L\colon H^1_{\mathrm{Weil}}\to S^1$, pull it back to $\ell=L\circ a$.
The lemma `wave_dual` recovers a unique pair $(z,u)$ from $\ell$.

* For the signs, `sign_dual` applies
  [`realEllipticLabel`](RealEllipticLabelProof.md) to the projections
  $p,q$ of $D\times\{\pm1\}$. Their joint map is the identity.
  Pull the character $s\mapsto\ell(s,0)$, viewed in $\mathbb C^\times$,
  back to $\ker q$ by $p$. The label theorem gives a $z$ whose label is
  this character. Evaluating at $(s,1)$ and using `signLabel_comm` gives
  $B(s,z)=B(z,s)=\ell(s,0)$.
* For the circles, put $u_i=\ell(1,e_i)$, where `basisWeight` represents
  the $i$-th standard basis vector. In `weight_product` the coordinate
  calculation $n=\sum_i n_i e_i$ becomes a product of integer powers in
  Lean's multiplicative notation. Applying the weight restriction of
  $\ell$ yields $\ell(1,n)=\prod_i u_i^{n_i}$.

Multiplying the restrictions gives the wave at $(z,u)$ for every frequency.
Conversely, evaluation at $(s,0)$ for all $s$ determines $z$ by symmetry
and `signLabel_injective`. Evaluation at $(1,e_i)$ gives exactly $u_i$ by
`wave_basis`. For $m=0$ the product is empty and a single sign remains.

Finally, `reverse_dual` uses `normalized_iff` and surjectivity of $a$ to
show that $c(z,u)$ represents $L$. Surjectivity of $c$ writes any other
representative in coordinates, where the uniqueness just proved applies.

## Scope and sources

This calculation uses the coordinate normalization of the statement for
the complex with differential $1-\theta$ and trivial rigidifying subgroup.
Kaletha, §5.2, (5.2.1) on p. 38 and Corollary 5.2.6 on p. 44
(`kaletha-disconnected-2210-02519-v2`), gives the general pairing and its
compatibilities. The two negations in Fact 5.2.1 and Lemma 5.2.5 cancel
in the Langlands comparison. The application concerns the torus pairing
in Kaletha–Mezo, Proposition 5.1.1, p. 31 (`kaletha-mezo-2605-06922-v1-pdf`),
in the setting of AGIKMS, Appendix E.1, pp. 195–197
(`agikms-2410-13504-v3-pdf`). The general arithmetic construction and
the ambient endoscopic character relation are outside the theorem.
