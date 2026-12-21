# A finite-order replacement for a semisimple element

The declarations live in the namespace `Langlands.Endoscopy.Data.OutKernel`. Here `conjLin d` is
the real linear map $X \mapsto d X d^{-1}$ on $M_n(\mathbb C)$ (module
`Langlands.Endoscopy.Data.OutFixedTorus`).

Conjugation by the semisimple element $\tilde s$ of an endoscopic datum need not have finite order.
This module replaces it by conjugation by an element $d$ of finite order. The replacement has the
same invariant subspaces and commutes with the same conjugations. The core theorem
`exists_mem_inv_mul_central` (module `Langlands.Endoscopy.Data.OutCentralizerCore`) then applies to
$d$.

## Diagonalization and the replacement

- `exists_conj_diagonalUnits`: a semisimple $s \in \mathrm{GL}_n(\mathbb C)$ (semisimple as an
  endomorphism of $\mathbb C^n$) is $P \operatorname{diag}(\lambda) P^{-1}$ for some invertible $P$
  and nonzero $\lambda_1, \dots, \lambda_n$. Its minimal polynomial is squarefree, hence separable,
  so it has distinct roots. The diagonalization is
  `Langlands.Jacquet.exists_conj_diagonal_of_splits`.
- `exists_finiteOrder_replacement`: for semisimple $s$ there are $d$ and $m > 0$ with $d^m = 1$
  such that
  1. conjugation by $d$ is a complex polynomial in conjugation by $s$: there are $N$ and
     $a_0, \dots, a_{N-1} \in \mathbb C$ with
     $d X d^{-1} = \sum_{k<N} a_k \, s^k X s^{-k}$ for all $X$;
  2. every matrix commuting with $d$ commutes with $s$.

Proof. Write $s = P \operatorname{diag}(\lambda) P^{-1}$.
`Langlands.Endoscopy.Data.exists_rootOfUnity_pattern` (module
`Langlands.Endoscopy.Data.OutFinitePattern`) gives $m$-th roots of unity $\nu_1, \dots, \nu_n$ with
two properties. First, $\nu_i = \nu_j$ exactly when $\lambda_i = \lambda_j$. Second, every
relation $\lambda_i \lambda_l = \lambda_j \lambda_k$ implies $\nu_i \nu_l = \nu_j \nu_k$. By the
second property, the value $\nu_i/\nu_j$ depends only on the ratio $\lambda_i/\lambda_j$. Lagrange
interpolation on the finite set of ratios gives a polynomial $p$ with
$p(\lambda_i/\lambda_j) = \nu_i/\nu_j$ for all $i, j$. Put
$d = P \operatorname{diag}(\nu) P^{-1}$. Conjugation by $\operatorname{diag}(\nu)$ multiplies the
$(i,j)$ entry by $\nu_i/\nu_j = p(\lambda_i/\lambda_j)$, which is $p$ applied to conjugation by
$\operatorname{diag}(\lambda)$. Conjugating by $P$ gives item 1, with $a_k$ the coefficients of
$p$. For item 2, a matrix commutes with $P \operatorname{diag}(\nu) P^{-1}$ exactly when its
$P$-conjugate has zero $(i,j)$ entries for $\nu_i \ne \nu_j$
(`Langlands.Shimura.commute_conj_diagonal_iff`). By the first property, the same holds with
$\lambda$ in place of $\nu$.

## Consequences for a subgroup normalized by s

- `conjLin_complex_smul`, `conjLin_pow_mem`, `conjLin_mem_of_sum`: if a real subspace $V$ is stable
  under multiplication by $i$ and under conjugation by $s$, it is stable under every complex
  polynomial in conjugation by $s$. In particular it is stable under conjugation by $d$.
- `conj_mem_of_conjLin_mem`: let $G$ be a closed connected subgroup. If conjugation by $d$
  preserves its Lie algebra, then $d$ normalizes $G$. The exponentials of the Lie algebra generate
  the identity component (`isExpLieAlgebra_of_isClosed`), and this component is all of $G$.
- `conjLin_eq_of_commute`: an element commuting with the closed subgroup $G$ fixes its Lie algebra
  under conjugation.
- `conjLin_comm_of_conj_eq`, `conjLin_comm_of_sum`: suppose $c s c^{-1} = z s$ with $z$ commuting
  with $G$, and suppose conjugation by $s$ and by $c$ preserve the Lie algebra. Then conjugation by
  $c$ commutes with conjugation by $s$ on the Lie algebra, and so it commutes with every complex
  polynomial in conjugation by $s$.
- `commutator_central`: let $G$ be closed and connected with Lie algebra stable under
  multiplication by $i$, let $s$ normalize $G$, and let $d$ be as in item 1 with $d^m = 1$. If
  $c \in G$ and $c s c^{-1} = z s$ with $z$ commuting with $G$, then $c d c^{-1} d^{-1}$ lies in
  $G$ and commutes with every element of $G$. The previous items show that conjugation by
  $c d c^{-1} d^{-1}$ fixes the Lie algebra pointwise. Here $d^{-1} = d^{m-1}$ preserves the Lie
  algebra. Since $G$ is connected, an element of $G$ commuting with all exponentials of its Lie
  algebra is central (`commute_of_forall_commute_expUnit`).
