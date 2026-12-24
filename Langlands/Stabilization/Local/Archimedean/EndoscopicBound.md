# Bounds for endoscopic weighted orbital integrals

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.3.4,
printed pp. 1023–1025 (source `moeglin-waldspurger-2016-twisted-stabilization-2`). The module
builds on `Langlands.Stabilization.Local.Archimedean.DiscriminantBound` (IX.3.2–3.3), whose
page explains the coordinates and the discriminant `rootDiscriminant`.

## The source

The setting is that of IX.3.2, with \((G,\tilde G,\mathbf a)\) arbitrary: \(\tilde M\) is a Levi
space, \(\tilde T\) a maximal twisted torus of \(\tilde M\), \(\eta\in\tilde T(\mathbb R)\), and
\(u\) a neighbourhood of \(0\) in \(\mathfrak t^{\theta,0}(\mathbb R)\) as there. In addition,
\(\tilde G\) is a connected component of a \(K\)-space \(K\tilde G\), and \(K\tilde M\) is the
corresponding Levi \(K\)-space. For \(f\in C_c^\infty(K\tilde G(\mathbb R))\) and
\(\exp(X)\eta\) strongly regular, MW have defined the endoscopic integral
\(I^{K\tilde G,\mathcal E}_{K\tilde M}(\exp(X)\eta,\omega,f)\).

**Lemma IX.3.4.** For every \(U\in\mathrm{Sym}(\mathfrak t)\) there is an integer \(N\) and, for
every \(f\), a \(c>0\) such that
\[
|\partial_U I^{K\tilde G,\mathcal E}_{K\tilde M}(\exp(X)\eta,f)|\le c\,D^{G_\eta}(X)^{-N}
\]
for every \(X\in u\) with \(\exp(X)\eta\) strongly regular in \(\tilde G(\mathbb R)\).

MW's proof writes the endoscopic integral as a finite sum in two layers.

1. They fix finitely many elliptic relevant endoscopic data \(\mathbf M'_i\) of
   \((M,\tilde M,\mathbf a)\) with auxiliary data, diagrams joining \(\eta\) to points
   \(\epsilon_i\) with isomorphisms \(\xi_i:\mathfrak t^\theta\to\mathfrak t^{M'_i}\), and a
   constant \(c_{\tilde T}\). Then
   \[
   \partial_U I^{K\tilde G,\mathcal E}_{K\tilde M}(\exp(X)\eta,f)=c_{\tilde T}\sum_i
   \Delta_{i,1}(\exp(\xi_i(X))\epsilon_{i,1},\exp(X)\eta)^{-1}\,
   \partial_{\Xi_i(U)}I^{K\tilde G,\mathcal E}_{K\tilde M}(\mathbf M'_i,\exp(\xi_i(X))\epsilon_{i,1},f).
   \]
2. For one \(\mathbf M'\) and \(U'\in\mathrm{Sym}(\mathfrak t^{M'})\), with \(\tilde s\) running
   over \(Z(\hat M)^{\Gamma_{\mathbb R},\hat\theta}/Z(\hat G)^{\Gamma_{\mathbb R},\hat\theta}\),
   \[
   \partial_{U'}I^{K\tilde G,\mathcal E}_{K\tilde M}(\mathbf M',\exp(Y)\epsilon_1,f)=\sum_{\tilde s}
   i_{\tilde M'}(\tilde G,\tilde G'(\tilde s))\,\tau(\tilde s,Y)\,
   \partial_{\Xi(\tilde s,U')}S^{\tilde G'_1(\tilde s)}_{\tilde M'_1(\tilde s),\lambda_1(\tilde s)}
   (\exp(Y)\epsilon_1(\tilde s),f^{\tilde G'_1(\tilde s)}).
   \]

Lemma IX.3.3 bounds each stable term by a negative power of \(D^{G'(\tilde s)_\epsilon}(Y)\).
Through \(\xi\), the roots of \(G'(\tilde s)_\epsilon\) are rational multiples of roots of
\(G_\eta\). Hence \(D^{G'(\tilde s)_\epsilon}(\xi(X))^{-1}\) is bounded by a constant times
\(D^{G_\eta}(X)^{-1}\) near \(0\), and the lemma follows.

## The module

As in `DiscriminantBound`, \(X\) ranges over a finite-dimensional real normed space `E`
standing for \(\mathfrak t^{\theta,0}(\mathbb R)\), roots are \(\mathbb R\)-linear forms
\(E\to\mathbb C\), `u` is bounded and `reg` is the set of regular points. The roots of
\(G'(\tilde s)_\epsilon\) are read in the coordinates \(X\) by composing with \(\xi\). Since
\(\xi\) is a linear isomorphism, \(D^{G'(\tilde s)_\epsilon}(\xi(X))\) is the discriminant
`rootDiscriminant` of the composed roots. So Lemma IX.3.3 for \(G'(\tilde s)\), applied on a
neighbourhood containing \(\xi(u)\), is a bound in the coordinates \(X\).

* `RootsDominated R' R` says that there are a map \(\iota\), injective on `R'` with values in
  `R`, and nonzero reals \(r_\beta\) with \(\beta=r_\beta\,\iota(\beta)\) for \(\beta\in R'\).
  It expresses MW's comparison of root systems; the multiples \(r_\beta\) may be any nonzero
  reals, and MW's are rational. Injectivity holds in MW's situation for the following reason.
  Let \(\iota(\beta)\) be the root of \(G_\eta\) that is a positive multiple of \(\beta\circ\xi\);
  it exists because \(-\alpha\) is a root whenever \(\alpha\) is. Two roots \(\beta_1,\beta_2\)
  with the same \(\iota\) are then positive multiples of each other, hence equal, because the
  root system of the reductive group \(G'(\tilde s)_\epsilon\) is reduced. If `R'` is dominated
  by `R`, then \(D_{R'}=K\,D_{R_0}\) for a constant \(K>0\) and the subset \(R_0=\iota(R')\) of
  `R`. Consequently \(D_{R'}(X)^{-1}\le c\,D_R(X)^{-1}\) on the bounded set `u`.
* `EndoscopicTransferStatement` is the deduction for one function. Suppose that
  \(\varphi=\sum_{i<n}b_i\psi_i\) on \(u\cap\mathrm{reg}\), where
  - each \(b_i\) is bounded on \(u\cap\mathrm{reg}\),
  - each \(\psi_i\) is bounded with exponent \(N_i\) (`IsBoundedWithExponent`) for a set of
    roots \(R_i\) dominated by `R`.

  Then \(\varphi\) is bounded for `R` with every exponent \(N\) that is at least all the
  \(N_i\).
* `EndoscopicExpansion E u reg R` is the data of the two expansions above, combined into one
  sum, with `R` the roots of \(G_\eta\).
  - A type `Operator` stands for the operators \(U\).
  - For each \(U\), `endoscopic U` is the set of the functions
    \(X\mapsto\partial_U I^{K\tilde G,\mathcal E}_{K\tilde M}(\exp(X)\eta,f)\) for all \(f\).
  - The field `expansion` gives, for each \(U\), finitely many terms indexed by pairs
    \((\mathbf M'_i,\tilde s)\), with the following data, none depending on \(f\):
    - a dominated set `Rs i` of roots, the roots of \(G'(\tilde s)_\epsilon\) composed with
      \(\xi_i\);
    - a set `A i` of functions, the functions
      \(X\mapsto\partial_{\Xi(\tilde s,\Xi_i(U))}S^{\tilde G'_1(\tilde s)}(\exp(\xi_i(X))\epsilon_1(\tilde s),f')\)
      for all test functions \(f'\) on \(\tilde G'_1(\tilde s)\). They are bounded for `Rs i`
      with one exponent for all of them, which is what Lemma IX.3.3 gives for
      \(G'(\tilde s)\).
    - a factor \(b_i(X)=c_{\tilde T}\,\Delta_{i,1}(\exp(\xi_i(X))\epsilon_{i,1},\exp(X)\eta)^{-1}\,
      i_{\tilde M'_i}(\tilde G,\tilde G'(\tilde s))\,\tau(\tilde s,\xi_i(X))\), bounded on
      \(u\cap\mathrm{reg}\).

    Every function of `endoscopic U` is then \(\sum_i b_i\psi_i\) on \(u\cap\mathrm{reg}\),
    with \(\psi_i\) in `A i`.

  The factors are bounded because of two facts. By IX.3.1 (3), the transfer factor
  \(\Delta_{i,1}(\exp(\xi_i(X))\epsilon_{i,1},\exp(X)\eta)\) is \(e^{\langle b_1,\xi_i(X)\rangle}\)
  times a function that is locally constant on the regular \(X\) near \(0\). The function
  \(\tau(\tilde s,\cdot)\) is smooth near \(0\).
* `EndoscopicExpansionBoundStatement` is Lemma IX.3.4 deduced from this data. For every
  operator \(U\), the functions of `endoscopic U` are bounded for `R` with one exponent
  (`IsUniformlyDiscriminantBounded`).
* `EndoscopicBoundStatement` is the conjunction of the two statements.

## Scope

The file defines neither \(K\)-spaces, the endoscopic integrals and the transfer factors, nor
the groups \(G'(\tilde s)\). It does not prove the two expansions of the endoscopic integral,
the bound for the stable terms, the boundedness of the factors or the comparison of root
systems. These enter through the field `expansion` of an `EndoscopicExpansion`. In abstract
form, `DiscriminantBound` deduces the bound for the stable terms from the recursion IX.3.3 (1).
The file states the two results and does not prove them.
