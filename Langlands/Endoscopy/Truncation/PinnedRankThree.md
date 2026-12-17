# Transport of the parameter in the two maximal parabolics of GL₃

Let $F$ be any number field. Use the upper minimal parabolic of
$\mathrm{GL}_3$, the diagonal torus, and the standard adelic compact.
Write $a=e_0-e_1$ and $b=e_1-e_2$ for the two simple roots, and
$\omega_a,\omega_b$ for their fundamental weights. We use Arthur's
dual coordinates and strict hatted cones (*A trace formula for reductive
groups I*, §1, pp. 915–917 and §5, p. 936, before Lemma 5.1). The pinned
involution $\theta$ of AGIKMS §1.4, p. 18, with trivial coefficient action,
exchanges $a$ and $b$. Its action on parameters is $\sigma=-w_0$.

## A summand on the constant automorphic function

The function $1$ has trivial central character and is invariant under all
translations. For a standard subset $J$ write $\kappa_J(T,x)$ for
`ArthurTruncation.Idempotence.cutoffKernel` on this function. This is the
product of the constant term and the hatted cutoff at $H(x)-T$, before
the alternating sign or the sum over rational cosets.

Choose $r\in\mathbb R$ and prescribe the following values.

| Vector | $\omega_a$ | $\omega_b$ |
|---|---:|---:|
| $T$ | $r+2$ | $r$ |
| $H(x)$ | $r+1$ | $r+1$ |
| $\sigma T$ | $r$ | $r+2$ |
| $H(\theta x)$ | $r+1$ | $r+1$ |

The last two rows use weight and height equivariance. The coordinates here
specify no central component. The construction uses linear combinations of
the two real simple coroots to realize the first two rows. For $J=\{a\}$
only $\omega_b$ is tested. For $J=\{b\}$ only $\omega_a$ is tested. Thus
$$
  \kappa_{\{a\}}(T,x)=1,\qquad
  \kappa_{\{b\}}(\sigma T,\theta x)=1,\qquad
  \kappa_{\{b\}}(T,\theta x)=0 .
$$
The tested differences are respectively $1,1,-1$. In particular
$\sigma T\ne T$. The last value concerns a single parabolic term and does
not imply an inequality of full truncations.

`constantTerm_const` proves integrability and the value of the integral
for any complex constant. The standard unipotent rational quotient is compact,
so the normalized Haar measure has mass one. `exists_positive_diagonal_height`
uses `PositiveRealTorus.exists_characterLog_eq` for the functional associated
to a real cocharacter. Evaluation of the Iwasawa height on the resulting
torus point gives the prescribed vector by `parameter_ext`.
`pinned_three_cutoffs` proves the displayed summand calculation for every
`IsPinned` automorphism **assuming** `PinnedConeStatement` and
`PinnedHeightStatement`. It enumerates the two simple roots, uses
`weight_coroot` to prescribe coordinates, and reduces `tauHat_eq` to the
single complementary inequality in each case.

## The full comparison

`PinnedRankThreeStatement` asks for a pinned automorphism and, for every
relative reflection datum and every $r$, witnesses $x,T$ as above for which
$$
  (\Lambda^T 1)(x)=(\Lambda^{\sigma T}1)(\theta x).
$$
The statement includes `ConvergesAt` on both sides, requiring integrability
of the constant terms and finiteness of the rational cosets with nonzero
cutoff for each standard parabolic. This is the specialization of the
equivariance law to the trivial twisting character, identity translates
and the constant function. No regularity assertion about $T$ is needed.
