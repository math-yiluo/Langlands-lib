# Zariski closure of the powers of a diagonalizable matrix

This file shows that the Zariski closure of the powers of a diagonalizable matrix
$Q\,\mathrm{diag}(\lambda)\,Q^{-1}$ contains every $Q\,\mathrm{diag}(\mu)\,Q^{-1}$ for which
$\mu$ satisfies all multiplicative relations among the entries of $\lambda$. This is one
inclusion of the classical description of the Zariski closure of a cyclic group of
diagonalizable matrices as a diagonalizable algebraic group. The proof here uses only
polynomial identities and avoids characters of tori.

## Statements

- `eval_conj_diagonal_eq_zero`: let $p$ be a complex polynomial in the $n^2$ matrix
  entries, let $Q,R$ be matrices and $\lambda,\mu\in\mathbb C^n$. Suppose every
  multiplicative relation $\prod_i\lambda_i^{\alpha_i}=\prod_i\lambda_i^{\beta_i}$ with
  $\alpha,\beta\in\mathbb N^n$ also holds for $\mu$. If $p$ vanishes at
  $Q\,\mathrm{diag}(\lambda^k)\,R$ for every $k\in\mathbb N$, then $p$ vanishes at
  $Q\,\mathrm{diag}(\mu)\,R$.
- `conj_diagonal_pow`: $(Q\,\mathrm{diag}(\lambda)\,Q^{-1})^k=Q\,\mathrm{diag}(\lambda^k)\,Q^{-1}$
  for $Q\in\mathrm{GL}_n(\mathbb C)$.
- `conj_diagonal_mem`: for a matrix L-group whose dual group $\hat G$ is cut out by
  polynomials in the entries (`MatrixLGroup.Algebraic`), take $s\in\hat G$ with
  $s=Q\,\mathrm{diag}(\lambda)\,Q^{-1}$. If $\mu$ satisfies every multiplicative relation
  of $\lambda$, then any invertible $x$ with $x=Q\,\mathrm{diag}(\mu)\,Q^{-1}$ lies in
  $\hat G$.

## Proof

The entries of $Q\,\mathrm{diag}(d)\,R$ are linear forms in $d$, namely
$\sum_l Q_{il}R_{lj}\,d_l$. Substituting them into $p$ (`MvPolynomial.bind₁`) gives a
polynomial $q$ in $n$ variables with $p(Q\,\mathrm{diag}(d)\,R)=q(d)$ for all $d$. Write
$q=\sum_{\alpha}c_\alpha X^\alpha$ and $b_\alpha=\prod_i\lambda_i^{\alpha_i}$. The
hypothesis says
$$\sum_\alpha c_\alpha\,b_\alpha^{\,k}=q(\lambda^k)=0\qquad(k\in\mathbb N).$$
By `Langlands.Group.PositivePowerPolynomial.sum_mul_apply_eq_zero_of_moments`, these
moment identities give $\sum_\alpha c_\alpha f(b_\alpha)=0$ for every function
$f:\mathbb C\to\mathbb C$. Choose $f$ with
$f(b_\alpha)=\prod_i\mu_i^{\alpha_i}$. This is well defined: $f(z)$ is computed from some
exponent $\beta$ with $b_\beta=z$, chosen by `Classical.epsilon`, and the relation
hypothesis makes the value independent of that choice. The identity then reads
$q(\mu)=0$.

For `conj_diagonal_mem`, every polynomial vanishing on $\hat G$ vanishes at
$s^k=Q\,\mathrm{diag}(\lambda^k)\,Q^{-1}$, because $s^k\in\hat G$. By the first statement it
vanishes at $x$, and `MatrixLGroup.Algebraic` gives $x\in\hat G$.
