# Proof of the Lemma of MW IX.1.4: $\partial_{S,\star}=\sum_u p_u\,\partial_{B_u}$

## Statement proved

`Langlands.Stabilization.Local.Archimedean.TwistedTorus.starOperatorStatement` proves
`Langlands.Stabilization.Local.Archimedean.StarOperatorStatement`
(`Langlands/Stabilization/Local/Archimedean/ArthurOperator.lean`): for a split Cartan
subalgebra $\mathfrak h$ of a finite-dimensional complex Lie algebra, a twist $\sigma_0$
normalizing $\mathfrak h$, the adjoint actions $\tau(X)$ of $\exp X$, a basis $e$ of
$\mathfrak h$, a real-regular $X_0\in\mathfrak h$, a basis $B$ of $\mathrm{Sym}(\mathfrak h)$
and $S\in\mathrm{Sym}(\mathfrak h)$, there are a finite set $s$ of indices and polynomials
$p_u$ in variables indexed by the roots $\chi$ with $\operatorname{Re}\chi(X_0)>0$ such that
$$\partial_{S,\star}\varphi(v)=\sum_{u\in s}p_u\big((1-(\chi)(\sigma_X))^{-1}\big)\,
\partial_{B_u}\varphi(v),\qquad X=\textstyle\sum_iv_ie_i,$$
for every $\varphi$ smooth on the regular set and every regular $v$. The theorem with the
hypotheses as arguments is `starOperator_eq_sum`.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`, IX.1.4, Lemma and its
proof, printed pp. 987–988 (PDF pp. 427–428). The proof there computes
$\partial_H(\alpha)(\gamma)=-\langle N_\alpha,H\rangle(\alpha)(\gamma)$ (1), deduces
$\partial_{H,\star}=\partial_H+\sum_{\alpha>0}\langle N_\alpha,H\rangle
(\tfrac12-(1-(\alpha)(\gamma))^{-1})$ for $H\in\mathfrak t$ (3), and composes. The Lean
proof follows this route; it keeps all roots of a set of orbit representatives as variables
until the last step and only then passes to the positive roots by
$(1-(\rho)(\gamma))^{-1}=1-(1-(-\rho)(\gamma))^{-1}$.

## Contents

Namespace `Langlands.Stabilization.Local.Archimedean.TwistedTorus`.

- `coordForm a`: the real-linear form $v\mapsto\sum_iv_ia_i$ on $\mathbb R^n$ with complex
  values (`coordForm_apply`, `coordForm_single`: its value at the $j$-th unit vector is $a_j$).
- `contDiff_expAffine`, `hasFDerivAt_expAffine`: $v\mapsto c\exp\ell(v)$ is smooth, with
  derivative $c\exp\ell(v)\cdot\ell$.
- `torusPartial_inv_one_sub`: for $w=(1-c\exp\ell)^{-1}$ at a point where
  $1-c\exp\ell\ne0$, $\partial_{e_j}w=\ell(e_j)\,(w-w^2)$.
- `euclideanPartial_prod_div`: $\big(\partial(\prod_if_i)/\partial v_j\big)/\prod_if_i=
  \sum_i(\partial f_i/\partial v_j)/f_i$ where all $f_i\ne0$.
- `neg_mem_cartanRoots`: $-\chi$ is a root when $\chi$ is (the vector $f$ of an
  $\mathfrak{sl}_2$-triple of $\chi$ is nonzero, since $[e,f]=h\ne0$).
- `rootInverse H X₀ ρ`: the polynomial $X_\rho$ if $\rho$ is positive, $1-X_{-\rho}$ if
  $-\rho$ is positive (and $0$ otherwise); `eval_rootInverse`: for a root $\rho$ and values
  $r$ with $r_{-\rho}r_\rho=1$ and $1-r_\rho\ne0$, evaluating at
  $X_\chi=(1-r_\chi)^{-1}$ gives $(1-r_\rho)^{-1}$. Real regularity of $X_0$
  (`IsRealRegular`: $\operatorname{Re}\rho(X_0)\ne0$ for every root) makes one of the two
  cases apply.
- `orbitCoeff σ₀ hσ₀ e χ`: the coordinates $N_\chi(e_i)$ of the orbit sum `orbitSum`;
  `orbitSum_torusPoint`: $N_\chi(\sum_iv_ie_i)=\sum_iv_iN_\chi(e_i)$;
  `twistRootValue_torusPoint`:
  $(\chi)(\sigma_X)=(\chi)(\sigma_0)\exp\big(\sum_iv_iN_\chi(e_i)\big)$.
- `starOperator_eq_sum` and `starOperatorStatement`.

## Proof of `starOperator_eq_sum`

1. `exists_starDiscriminant_torus_eq_prod` (`TwistedTorusDiscriminant.lean`) gives a finite
   set $R$ of roots with $D_\star(\sigma_X)=\prod_{\rho\in R}(1-c_\rho(v))$ for all $v$,
   where $c_\rho(v)=(\rho)(\sigma_X)=(\rho)(\sigma_0)\exp\ell_\rho(v)$,
   $\ell_\rho=$ `coordForm (orbitCoeff σ₀ hσ₀ e ρ)` (`twistRootValue_torusPoint`).
2. By `isRegularTwist_torus_iff`, the regular set `torusRegular H σ₀ τ e` is
   $\{v:\prod_{\rho\in R}(1-c_\rho(v))\ne0\}$, which is open, and on it every
   $1-c_\rho\ne0$.
3. Take the variables $w_\rho=(1-c_\rho)^{-1}$, $\rho\in R$, smooth on the regular set
   (`ContDiffOn.inv`). By `torusPartial_inv_one_sub`,
   $\partial_{e_j}w_\rho=N_\rho(e_j)(w_\rho-w_\rho^2)$. By `euclideanPartial_prod_div`
   and $-c_\rho/(1-c_\rho)=1-w_\rho$,
   $\tfrac12(\partial D_\star/\partial v_j)/D_\star=\tfrac12\sum_{\rho\in R}
   N_\rho(e_j)(1-w_\rho)$, a polynomial in the $w_\rho$ (the counterpart of formula (3) of
   the source, over the orbit representatives $R$ instead of the positive roots).
4. `isFoldCombination_starOperator` and `exists_sum_basis_of_list`
   (`StarOperatorExpansion.lean`) then give $s$ and polynomials $p'_u$ in the $w_\rho$ with
   $\partial_{S,\star}\varphi(v)=\sum_{u\in s}p'_u(w(v))\,\partial_{B_u}\varphi(v)$.
5. The answer is $p_u=p'_u(\texttt{rootInverse}\ \rho)$ (`MvPolynomial.bind₁`). By
   `eval_bind₁` and `eval_rootInverse` (with `twistRootValue_torus_neg_mul`:
   $(-\rho)(\sigma_X)(\rho)(\sigma_X)=1$), evaluating $p_u$ at
   $X_\chi=(1-(\chi)(\sigma_X))^{-1}$ gives $p'_u(w(v))$.

`starOperatorStatement` introduces the hypotheses of `StarOperatorStatement` and applies
`starOperator_eq_sum`.

## Dependencies

`TwistedTorusRoots.lean`, `TwistedTorusDiscriminant.lean` and `StarOperatorExpansion.lean`
in the same directory, and Mathlib (`HasFDerivAt.cexp`, `hasDerivAt_inv`,
`HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.finsetProd`, `ContDiffOn.inv`).
