# Proof of the root lifting formula

`liftWeight` proves `LiftWeightStatement` for every universe `u` of the
Euclidean space. The argument is the calculation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.10, printed
pp. 297–298: the factorization (3) on p. 297, the substitution of relation
II.1.7(11) at the top of p. 298, the sum over the sets
$\beta=\{\beta_1,\dots,\beta_n\}$ lifting $\alpha$, and the volume
computation $mm'_\beta=d^{\tilde G}_{\tilde R}(\tilde M,\tilde L_\beta)m_\beta$
on p. 298.

## Normalization

As on p. 297, coroots are normalized by **pairing one**
($\langle\alpha_i,\check\alpha_i\rangle=1$). In the Lean statement
`IsNormalizedCoroot χ c` says $\chi(c)=1$ and
$\langle c,x\rangle=\|c\|^2\chi(x)$ for every $x$, so $c$ is the vector of
the normal line to $\ker\chi$ on which $\chi$ takes the value one. All
volumes are Euclidean: `rootVolume` is the square root of the Gram
determinant, `basisWeight χ ρ A` is `rootVolume ρ A` times the product of
the signs of $\chi_\alpha(\rho_\alpha)$ (the term
$m(\alpha,\gamma)\operatorname{sgn}(\alpha,\gamma)$ of II.3.2), and
`descentD` is computed with the same Euclidean measures. The signs are part
of the weight; the volumes are nonnegative.

The last display on p. 298 prints the subscript $\tilde M$ in
$d^{\tilde G}_{\tilde M}(\tilde M,\tilde L_\beta)$; the display before it
and the lemma on p. 297 have $d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)$,
which is the coefficient `descentD aG aR aM` of the statement.

## Expansion over unordered lifts

`prod_sum_lifts` is the first assertion. Write the product over the upper
set $A$ of the sums over the fibres $\{\beta\in S: r\beta=\alpha\}$ as a sum
over choice functions $p$ with $p(\alpha)\in S$ and $r(p(\alpha))=\alpha$
(`Finset.prod_univ_sum`). Such a function is injective because $r$ recovers
its argument. The map $p\mapsto p(A)$ is a bijection onto `rootLifts S res A`:
its image lies in $S$, restriction is injective on it and maps it onto $A$;
two choice functions with the same image agree, since restriction is
injective on that image; and a lift $B$ is the image of the choice function
picking the unique element of $B$ over each $\alpha$. The product over $A$
of the chosen $x_{p(\alpha)}$ equals the product over $p(A)$ because $p$ is
injective. Since lifts are indexed as sets, no ordering of the roots enters.

## Geometry of one lift

Fix a lift $B$ and write $U=\mathcal A_M\cap\mathcal A_G^\perp$,
$W=\operatorname{span}\{b_\beta:\beta\in B\}$ and
$\mathcal A_L=W^\perp\cap\mathcal A_R$ (`liftLevi aR b B`). The private
lemma `lift_geometry` proves three facts.

* $\mathcal A_G\subseteq\mathcal A_L$, since $W\subseteq\mathcal A_R\cap
  \mathcal A_G^\perp$ and $\mathcal A_G\subseteq\mathcal A_M\subseteq
  \mathcal A_R$.
* The $b_\beta$ form a basis of $\mathcal A_R\cap\mathcal A_L^\perp$. This
  space equals $W$ because $W\subseteq\mathcal A_R$
  (`Submodule.orthogonal_inf_orthogonal_inf_of_le`). By
  `IsNormalizedCoroot.project`, $\operatorname{pr}_U b_\beta=t_\beta
  c_{r\beta}$ with $t_\beta=\chi_{r\beta}(b_\beta)>0$. The $c_{r\beta}$ are
  distinct members of the basis of $U$, since $r$ is injective on $B$, so the
  projections are linearly independent, hence so are the $b_\beta$, and they
  form a basis of their span (`Module.Basis.span`).
* $d^G_R(M,L)\ne0$. The descent projection
  $\mathcal A_R\cap\mathcal A_L^\perp\to U$ maps this basis to the
  independent family $t_\beta c_{r\beta}$, so it is injective. Both spaces
  have dimension $|B|=|A|$, so it is bijective, and
  `GMFamily.dDescent_ne_zero_iff` gives the nonvanishing.

The third fact is the nonvanishing part of the second assertion of the
statement.

## The weight identity

Put $x_\beta=\chi_{r\beta}(\operatorname{pr}_U\tau_\beta)$. Formula (3),
which is `basisWeight_coroot` (the first part of `corootVolume`), gives
$w_\rho(A)=\operatorname{vol}(c_A)\prod_{\alpha\in A}\chi_\alpha(\rho_\alpha)$.
The hypothesis $\rho_\alpha=\sum_{r\beta=\alpha}\operatorname{pr}_U\tau_\beta$
turns each factor into $\sum_{r\beta=\alpha}x_\beta$, and `prod_sum_lifts`
turns the product into $\sum_B\prod_{\beta\in B}x_\beta$.

For a lift $B$ write $\tau_\beta=s_\beta b_\beta$. Then
$x_\beta=s_\beta t_\beta=t_\beta\,\psi_\beta(\tau_\beta)$, using
$\chi_{r\beta}(c_{r\beta})=1=\psi_\beta(b_\beta)$. The third part of
`corootVolume`, applied with the basis of
$\mathcal A_R\cap\mathcal A_L^\perp$ above and $r(B)=A$, gives
$\operatorname{vol}(c_A)\prod_{\beta\in B}t_\beta
=d^G_R(M,L)\operatorname{vol}(b_B)$, the identity
$mm'_\beta=d^{\tilde G}_{\tilde R}(\tilde M,\tilde L_\beta)m_\beta$. Formula
(3) for the lower vectors, again `basisWeight_coroot`, turns
$\operatorname{vol}(b_B)\prod_{\beta\in B}\psi_\beta(\tau_\beta)$ into
$w_\tau(B)$. Summing over the lifts gives
$w_\rho(A)=\sum_B d^G_R(M,L_B)\,w_\tau(B)$.

The proof uses `basisWeight_coroot`, `IsNormalizedCoroot.project` and
`corootVolume` from the module
`Langlands.Stabilization.Local.Weighted.Expansions.CorootVolumeProof`, and
`descentProjection` and `dDescent_ne_zero_iff` from
`Langlands.LinearAlgebra.GMFamilyDescentVolume`.
