# Projection and signed volumes of normalized coroots

`corootVolume` proves `CorootVolumeStatement` in its universe parameter
`u` of the real inner product space $E$. It is the conjunction of
`basisWeight_coroot`, `IsNormalizedCoroot.project` and a direct proof of
the third clause.

**Source.** Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
II.3.10 "Termes $\rho_J$ et induction", in the proof of the lemma on
printed pp. 297–298 (PDF pp. 325–326): equation (3) on p. 297 and the
calculation $mm'_\beta=d_{\tilde R}^{\tilde G}(\tilde M,\tilde
L_\beta)m_\beta$ on p. 298.

**Normalization.** The source fixes for each root $\alpha_i$ a coroot
$\check\alpha_i$ normalized by $\langle\alpha_i,\check\alpha_i\rangle=1$
(p. 297, "(sic !)"). In the Euclidean space $E$ of the split components,
`IsNormalizedCoroot χ c` takes $c$ on the normal line to $\ker\chi$:
$\chi(c)=1$ and $\langle c,x\rangle=\|c\|^2\chi(x)$ for every $x$. The
volumes $m$, $m_\beta$ and `rootVolume` are square roots of Gram
determinants for the inner product on $E$. For an independent family
this is the volume of the quotient of its real span by the
$\mathbb Z$-module it spans, as in the source. The
coefficient `descentD aG aR aM aL` is `GMFamily.dDescent aM aG aR aL`,
the descent coefficient for the same Euclidean measures.

## Equation (3): signed volumes (p. 297)

`rootVolume_eq_gram` identifies `rootVolume c B` with the Gram volume
`GMFamily.gramVolume` of the family $(c_\alpha)_{\alpha\in B}$, by
`GMFamily.gramVolume_eq_sqrt_det`.

In `basisWeight_coroot`, let $t_\alpha=\chi_\alpha(\rho_\alpha)$. The
hypothesis gives $\rho_\alpha=s\,c_\alpha$ for some real $s$, and
$\chi_\alpha(c_\alpha)=1$ forces $s=t_\alpha$. So the family $\rho$ is
the family $c$ transformed by the diagonal matrix of the $t_\alpha$, and
`GMFamily.gramVolume_transform` gives
$\operatorname{vol}(\rho_B)=\bigl|\prod_\alpha t_\alpha\bigr|\operatorname{vol}(c_B)$.
By definition `basisWeight χ ρ B` is
$\operatorname{vol}(\rho_B)\prod_\alpha\operatorname{sign}(t_\alpha)$.
The private lemma `abs_sign`, $|t|\operatorname{sign}(t)=t$, holds for
every real $t$, including $t=0$ and $t<0$. Hence
$$
\operatorname{vol}(\rho_B)\prod_{\alpha\in B}\operatorname{sign}(t_\alpha)
=\operatorname{vol}(c_B)\prod_{\alpha\in B}\chi_\alpha(\rho_\alpha).
$$
When some $\rho_\alpha$ is zero, both sides vanish, so no
nondegeneracy of $\rho$ is assumed.

## Projection of a normalized coroot (p. 298)

`IsNormalizedCoroot.project` takes normalized coroots $c$ of $\chi$ and
$b$ of $\psi$, with $c\in U$ and $\psi=\chi$ on $U$. The two formulas for
$\langle c,b\rangle$ give
$$
\|c\|^2\chi(b)=\langle c,b\rangle=\|b\|^2\psi(c)=\|b\|^2\chi(c)=\|b\|^2 .
$$
Since $\psi(b)=1$, $b\neq0$, so $\|b\|^2>0$ and therefore $\chi(b)>0$.
The vector $\chi(b)c$ lies in $U$. For $x\in U$,
$\langle b-\chi(b)c,x\rangle=\|b\|^2\chi(x)-\chi(b)\|c\|^2\chi(x)=0$,
so `Submodule.eq_starProjection_of_mem_of_inner_eq_zero` identifies
$\chi(b)c$ with the orthogonal projection of $b$ to $U$. In the source
this is the step
$\langle\alpha_i,\rho(\beta_i,u\eta)\rangle=
\langle\alpha_i,\check\beta_i\rangle\langle\beta_i,\rho(\beta_i,u\eta)\rangle$:
the projection of $\check\beta_i$ to $\mathcal A_{\tilde M}^{\tilde G}$
is $\check\beta_{i,\tilde M}=\langle\alpha_i,\check\beta_i\rangle\check\alpha_i$.

## The descent volume identity (p. 298)

Put $U=\mathcal A_M\cap\mathcal A_G^\perp$ (`aM ⊓ aGᗮ`) and
$t_\beta=\chi_{\mathrm{res}(\beta)}(b_\beta)$. Let $v$ be the given basis
of $\mathcal A_R\cap\mathcal A_L^\perp$ with $v_\beta=b_\beta$.

1. By `IsNormalizedCoroot.project`, applied to $c_{\mathrm{res}(\beta)}$
   and $b_\beta$, each $t_\beta$ is positive, and
   `GMFamily.descentProjection aM aG aR aL` sends $v_\beta$ to
   $t_\beta\,c_{\mathrm{res}(\beta)}$, since that map is the orthogonal
   projection to $U$ restricted to $\mathcal A_R\cap\mathcal A_L^\perp$.
2. Under the inclusions $\mathcal A_G\le\mathcal A_M\le\mathcal A_R$,
   $\mathcal A_G\le\mathcal A_L$ and $d_R^G(M,L)\neq0$,
   `GMFamily.dDescent_mul_gramVolume` gives
   $d_R^G(M,L)\operatorname{vol}(v)=\operatorname{vol}(\text{projected }v)$.
3. `GMFamily.gramVolume_subtype` passes from the subspace to $E$, and
   `GMFamily.gramVolume_smul` with the positive $t_\beta$ gives
   $\operatorname{vol}(\text{projected }v)=\prod_\beta t_\beta\cdot
   \operatorname{vol}\bigl((c_{\mathrm{res}(\beta)})_{\beta\in B}\bigr)$.
4. The private lemma `rootVolume_image` uses the injectivity of
   $\mathrm{res}$ on $B$ to build the bijection of $B$ with its image and
   applies `GMFamily.gramVolume_reindex`, so the last volume is
   `rootVolume c (B.image res)`. Finally
   $\operatorname{vol}(v)=$ `rootVolume b B`.

Equating the two expressions gives
$$
\operatorname{vol}(c_{\mathrm{res}(B)})\prod_{\beta\in B}
\chi_{\mathrm{res}(\beta)}(b_\beta)=d_R^G(M,L)\operatorname{vol}(b_B),
$$
which is $mm'_\beta=d_{\tilde R}^{\tilde G}(\tilde M,\tilde
L_\beta)m_\beta$ with $m$ the volume of the restricted coroots,
$m'_\beta=\prod_i\langle\alpha_i,\check\beta_i\rangle$ and $m_\beta$ the
volume of the coroots $\check\beta_i$. The source calls this "un calcul
simple"; here it is the descent coefficient computed as the determinant
of the projection.
