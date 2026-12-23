# Changing the local elliptic Levi spaces

`PlaceRegroupStatement` gives the change of local bottom in the proof of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.4.5(i), pp. 687–690, especially the proof of (5) on p. 690. It applies
that coefficient calculation to X.4.7 (2), p. 1199, with the height
integrals of X.4.6 (2), p. 1197. A globally elliptic datum of $\tilde M$
can be elliptic locally for a smaller $\tilde R_v\subseteq\tilde M_v$.
Work in the relevant case, with these $\tilde R_v$ as the local bottoms
in `PlaceCharacter` and in the real spaces `P` of `PlaceSpaces`.

## Relative volumes

Write $m=(\tilde M_v)_v$. In `PlaceRefinement`, $B_v(l_v)$ is the relative
space $\mathcal A_{\tilde R_v}^{\tilde L_v}$ in a common Euclidean space.
The spaces at different places are orthogonal, take joins to sums, and
span $V_l=\bigoplus_v B_v(l_v)$. The subspace $U$ is the complement of
the diagonal global bottom split component inside the product of the
local bottom components, so $V_m\subseteq U$. Assume global Levis are
distinguished by their relative spaces. Use Euclidean measures and
`GMFamily.measureFactor` throughout, extended by zero off the join
condition and when the sum is not direct.

`outer P m g p` is the coefficient relative to $m$, computed on the
orthogonal complement of $V_m$. Write it as $d_m^g(M,p)$ and write
`P.d g l` as $d_R^g(M,l)$. Then
$$
 d_m^g(M,p)\prod_v d_{R_v}^{p_v}(m_v,l_v)
   = \mathbf 1_{p=m\vee l}\, d_R^g(M,l).
$$
Summing in $p$ gives the coefficient $X$ of p. 690 in the product of
local spaces. This is the finite-place-set version of that calculation.

## Applying the identity to the character

Fix the representation, spectral parameter and global height, with the
same normalization of constant terms and transfer as in `PlaceCharacter`.
For factorizable compatible constant terms $z$ of $f$, let $A_{v,l_v}$
be the endoscopic character evaluated on $z_{v,l_v}$. The function
`localSum` is $B_{v,p_v}(y)=\sum_{l_v} d_{R_v}^{p_v}(m_v,l_v)A_{v,l_v}(y)$.
The third conclusion replaces the refined splitting of `D.endoscopic`
by the sum in $p$ of $d_m^g(M,p)$ times the integral of the product of
these functions. Integrability is asserted for nonzero outer coefficient
under convergence of the original transferred terms.

In product coordinates write the total fibre as $H\times\prod_v T_v$.
Here $h\in H$ fixes the heights at $m$ with projected sum $X$, and
$y_v(h,s_v)$ runs over heights at $R_v$ above that local height. Use
quotient measures in the chosen Haar frames, including counting measure
for discrete directions. With sigma-finite local measures $\nu_v$ and
product measure on the total fibre, the formula becomes
$$
 I^{g,\mathcal E}(f)=\sum_p d_m^g(M,p)
 \int_H\prod_v\left(\int_{T_v}B_{v,p_v}(y_v(h,s_v))\,d\nu_v(s_v)\right)d\mu(h).
$$
The measured coordinates are inputs. The result does not construct Haar
frames or establish convergence of the original local characters.
