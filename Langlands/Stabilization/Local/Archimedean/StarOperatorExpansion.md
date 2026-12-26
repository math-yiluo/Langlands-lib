# Expanding $\partial_{S,\star}$ in the operators $\partial_U$ with polynomial coefficients

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`, IX.1.4, printed
pp. 987–988 (PDF pp. 427–428), proof of the Lemma: by (3),
$\partial_{H,\star}=\partial_H+(\text{a polynomial in the }(1-(\alpha)(\gamma))^{-1})$ for
$H\in\mathfrak t$, the derivatives of these functions are again polynomials in them, and
composing gives the coefficients $b(U;H)$ for every $H\in\mathrm{Sym}(\mathfrak t)$. This
file is the general calculus behind that argument, with no Lie theory.

## Setting

The operators are those of `Langlands/Stabilization/Local/Archimedean/ArthurOperator.lean`
on functions $\mathbb R^n\to\mathbb C$: `torusPartial j` is $\partial_{e_j}=-\partial/\partial v_j$,
`starPartial D j` is $\partial_{e_j,\star}\varphi=-\partial\varphi/\partial v_j+
\tfrac12\big((\partial D/\partial v_j)/D\big)\varphi$, `operatorMonomial` composes powers of
such operators in the order $j=0,\dots,n-1$, and `torusOperator e U`, `starOperator e D S`
are $\partial_U$ and $\partial_{S,\star}$ for $U,S\in\mathrm{Sym}(\mathfrak h)$ written in the
basis $e$ (`SymmetricAlgebra.equivMvPolynomial`). `euclideanPartial j` is
$\partial/\partial v_j$ (`SingularDerivativeBound.lean`).

## Contents

Namespace `Langlands.Stabilization.Local.Archimedean.TwistedTorus`.

- Calculus: `torusPartial_congr` (locality), `torusPartial_const`, `torusPartial_add`,
  `torusPartial_mul` (Leibniz rule), `differentiableAt_of_contDiffOn`,
  `contDiffOn_torusPartial`, `contDiffOn_iterate_torusPartial` on an open set $U$.
- `torusFold l k φ`: the composite of $\partial_{e_j}^{k_j}$ over the indices $j$ of a list
  $l$, so that `torusFold (List.finRange n) k = operatorMonomial torusPartial k`
  (`torusFold_finRange`); `torusFold_add_single`, `torusFold_erase`, `torusFold_congr`,
  `contDiffOn_torusFold`.
- For a family $w=(w_i)_{i\in\iota}$ of smooth functions on $U$: `contDiffOn_eval` ($q(w)$ is
  smooth) and `torusPartial_eval`: if $\partial_{e_j}w_i=(dw_{j,i})(w)$ on $U$ for polynomials
  $dw_{j,i}$, then $\partial_{e_j}(q(w))=(\delta_j q)(w)$, with $\delta_j$ the derivation of
  $\mathbb C[X_i]$ with $\delta_jX_i=dw_{j,i}$ (`MvPolynomial.mkDerivation`).
  `eval_bind₁`: evaluating a substitution $q(W_i)$ is evaluating $q$ at the values of the
  $W_i$.
- `IsFoldCombination U w l 𝒪`: there is a finite list of pairs $(k,q)$ with
  $\mathcal O\varphi=\sum q(w)\,\partial^k\varphi$ on $U$ for every $\varphi$ smooth on $U$,
  $\partial^k$ taken along $l$. It is closed under sums, constant multiples, and extending
  $l$ by an index not in it (`IsFoldCombination.zero`, `.add`, `.const_mul`, `.sum`,
  `.cons`).
- With the hypotheses `hdw` above and `hD`: $\tfrac12(\partial D/\partial v_j)/D=G_j(w)$ on
  $U$ for polynomials $G_j$:
  - `IsFoldCombination.star`, `IsFoldCombination.iterate_star`: $\partial_{e_j,\star}$ and
    its powers preserve the combinations along $j::l$, for $j\notin l$;
  - `isFoldCombination_foldr_starPartial`, and the main result
    `isFoldCombination_starOperator`: every $\partial_{S,\star}$ is such a combination along
    $[0,\dots,n-1]$.
- `exists_sum_basis_of_list`: for a basis $B$ of $\mathrm{Sym}(\mathfrak h)$, every
  $\sum q(w)\,\partial^k$ along $[0,\dots,n-1]$ equals $\sum_{u\in s}p_u(w)\,\partial_{B_u}$
  for a finite set $s$ and polynomials $p_u$, as an identity of functions of the values $w$
  (supporting lemmas `operatorPolynomial_eq_sum_of_subset`, `operatorPolynomialₗ`,
  `torusOperator_eq_operatorPolynomialₗ`, `torusOperator_monomial`,
  `torusOperator_eq_sum_basis`).

## Proofs

- `torusPartial_eval`: induction on $q$ (constants, sums, products with a variable $X_i$),
  using the Leibniz rule and the hypothesis on $\partial_{e_j}w_i$.
- `IsFoldCombination.star`: $\partial_{e_j,\star}\psi=\partial_{e_j}\psi+G_j(w)\psi$. For
  $\psi=\sum q(w)\,\partial^k\varphi$ on the neighbourhood $U$ of $v$, the Leibniz rule gives
  $\partial_{e_j}(q(w)\,\partial^k\varphi)=(\delta_jq)(w)\,\partial^k\varphi+
  q(w)\,\partial_{e_j}\partial^k\varphi$, and since $j$ is the first index of the list,
  $\partial_{e_j}\partial^k=\partial^{k+e_j}$ (`torusFold_add_single`). The new list is
  $\{(k,\delta_jq+G_jq)\}\cup\{(k+e_j,q)\}$. No commutation of partial derivatives is
  needed.
- `isFoldCombination_foldr_starPartial`: induction on the list $l$ without repetition; the
  operator for $j::l$ is $\partial_{e_j,\star}^{m_j}$ applied to the operator for $l$, a
  combination along $l$ and hence along $j::l$ (`.cons`).
- `isFoldCombination_starOperator`: $\partial_{S,\star}$ is a finite linear combination of
  the monomials `operatorMonomial (starPartial D) m`.
- `exists_sum_basis_of_list`: induction on the list; $\partial^k=\partial_{M_k}$ for the
  element $M_k$ of $\mathrm{Sym}(\mathfrak h)$ with coordinates the monomial $k$, and
  $U\mapsto\partial_U\varphi(x)$ is linear, so expanding $M_k$ in $B$ gives
  $\partial^k=\sum_u B^*_u(M_k)\,\partial_{B_u}$.
