# Elliptic replacement of a semisimple element

Let $\hat G\subseteq\mathrm{GL}_n(\mathbb C)$ be the dual group of a matrix L-group that is
cut out by polynomials in the entries (`MatrixLGroup.Algebraic`). The main result,
`exists_elliptic_replacement`, replaces a semisimple $s\in\hat G$ by an element
$s'\in\hat G$ that has the same centralizer in $\mathrm{GL}_n(\mathbb C)$ and whose
eigenvalues all have absolute value $1$. The point is that $s'$ then lies in a compact
subgroup of $\hat G$, see `EllipticCompact`.

The map used below is not the polar part $z/|z|$ of an eigenvalue: that map can identify
distinct eigenvalues such as $1$ and $2$, which would enlarge the centralizer. The
construction twists the polar part by a small character of $|z|$.

## Statements

- `exists_conj_diagonal_of_isSemisimple`: an invertible complex matrix $s$ for which
  `Matrix.toLin' s` is semisimple satisfies $s=Q\,\mathrm{diag}(\lambda)\,Q^{-1}$ for some
  $Q\in\mathrm{GL}_n(\mathbb C)$ and $\lambda\in(\mathbb C^\times)^n$.
- `ellipticPart ε z` $=z\exp((-1+i\varepsilon)\log|z|)$, that is
  $(z/|z|)\,|z|^{i\varepsilon}$ for $z\ne0$. `ellipticPart_mul` and
  `norm_ellipticPart` show that it is multiplicative on $\mathbb C^\times$ with values of
  absolute value $1$, and `ellipticHom ε` is the resulting homomorphism
  $\mathbb C^\times\to\mathbb C^\times$.
- `countable_ellipticHom_eq_one`: for $q\ne1$ only countably many $\varepsilon\in\mathbb R$
  satisfy `ellipticHom ε q = 1`.
- `exists_ellipticHom_injective`: for finitely many $\lambda_i\in\mathbb C^\times$ some
  $\varepsilon$ makes `ellipticHom ε` injective on $\{\lambda_i\}$.
- `commute_conj_diagonal_iff`: if $\lambda_i=\lambda_j\iff\mu_i=\mu_j$ for all $i,j$, then a
  matrix commutes with $Q\,\mathrm{diag}(\lambda)\,Q^{-1}$ if and only if it commutes with
  $Q\,\mathrm{diag}(\mu)\,Q^{-1}$.
- `exists_elliptic_replacement`: for $s\in\hat G$ with `Matrix.toLin' s` semisimple there
  are $Q$, $\mu\in(\mathbb C^\times)^n$ with all $|\mu_i|=1$, and
  $s'=Q\,\mathrm{diag}(\mu)\,Q^{-1}\in\hat G$, such that for every
  $g\in\mathrm{GL}_n(\mathbb C)$, $sg=gs\iff s'g=gs'$.

## Proofs

*Diagonalization.* Semisimplicity makes the minimal polynomial of $s$ squarefree, hence
separable over $\mathbb C$. Its roots are therefore distinct, and it splits.
`Langlands.Jacquet.exists_conj_diagonal_of_splits` then conjugates $s$ to an invertible
diagonal matrix.

*Countability.* Let $r=\log|q|$. If `ellipticHom ε₀ q = 1` for some $\varepsilon_0$, then
$\exp((-1+i\varepsilon)r)=q^{-1}$ for every $\varepsilon$ in the set. In particular
$r\ne0$, since otherwise $q^{-1}=1$. Two such $\varepsilon,\varepsilon_0$ satisfy
$\exp((-1+i\varepsilon)r)=\exp((-1+i\varepsilon_0)r)$. Comparing imaginary parts of the
logarithms gives $\varepsilon r=\varepsilon_0r+2\pi k$ for an integer $k$. So the set lies
in the countable set $\{\varepsilon_0+2\pi k/r : k\in\mathbb Z\}$.

*Separation.* The set of bad $\varepsilon$ is the union, over the finitely many pairs
$\lambda_i\ne\lambda_j$, of the countable sets where `ellipticHom ε` $(\lambda_i/\lambda_j)=1$.
It is countable, and $\mathbb R$ is not (`Cardinal.not_countable_real`). Any
$\varepsilon$ outside it works, because `ellipticHom ε` is a homomorphism.

*Centralizers.* Conjugating by $Q$ reduces the claim to diagonal matrices. A matrix $h$
commutes with $\mathrm{diag}(d)$ if and only if $h_{ij}=0$ whenever $d_i\ne d_j$, because
$(h\,\mathrm{diag}(d))_{ij}=h_{ij}d_j$ and $(\mathrm{diag}(d)\,h)_{ij}=d_ih_{ij}$. This
condition depends only on the pattern of equal entries of $d$.

*Replacement.* Diagonalize $s=Q\,\mathrm{diag}(\lambda)\,Q^{-1}$, choose $\varepsilon$ with
`ellipticHom ε` injective on the $\lambda_i$, and put $\mu_i$ = `ellipticHom ε` $(\lambda_i)$
and $s'=Q\,\mathrm{diag}(\mu)\,Q^{-1}$. Then $|\mu_i|=1$. Injectivity gives
$\lambda_i=\lambda_j\iff\mu_i=\mu_j$, so the centralizers agree by
`commute_conj_diagonal_iff`. Since `ellipticHom ε` is a homomorphism, every relation
$\prod\lambda_i^{\alpha_i}=\prod\lambda_i^{\beta_i}$ is carried to the same relation for
$\mu$. Hence $s'\in\hat G$ by `conj_diagonal_mem` of `DiagonalZariski`.
