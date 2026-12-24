# Bounds by negative powers of the discriminant

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.3.2–3.3, printed pp. 1021–1023 (source `moeglin-waldspurger-2016-twisted-stabilization-2`).

## The source

Let \(\tilde M\) be a Levi space of \(\tilde G\) over \(\mathbb R\), \(\tilde T\) a maximal twisted
torus of \(\tilde M\) and \(\eta\in\tilde T(\mathbb R)\), with \(\omega\) trivial on
\(T(\mathbb R)^\theta\). MW fix open neighbourhoods \(u\subset u'\) of \(0\) in
\(\mathfrak t^{\theta,0}(\mathbb R)\) such that the closure of \(u\) is compact and contained in
\(u'\) (conditions IX.3.2 (1)–(3)). For \(X\) in \(\mathfrak t^{\theta,0}(\mathbb R)\) the Weyl
discriminant of \(G_\eta\) is \(D^{G_\eta}(X)=\prod_\alpha|\alpha(X)|\), the product over the
roots of \(G_\eta\).

* IX.3.2 (4), a lemma of Arthur cited in MW as [9] lemma 13.2: for every
  \(U\in\mathrm{Sym}(\mathfrak t)^{\theta,\omega}\) there is an integer \(N\) and, for every
  \(f\in C_c^\infty(\tilde G(\mathbb R))\), a \(c>0\) such that
  \[
  |\partial_U I^{\tilde G}_{\tilde M}(\exp(X)\eta,\omega,f)|\le c\,D^{G_\eta}(X)^{-N}
  \]
  for every \(X\in u\) with \(\exp(X)\eta\) strongly regular in \(\tilde G(\mathbb R)\).
* Lemma IX.3.3: when \((G,\tilde G,\mathbf a)\) is quasi-split and an inner twist, the same bound
  holds for the stable integrals \(\partial_U S^{\tilde G}_{\tilde M}(\exp(X)\eta,f)\),
  \(U\in\mathrm{Sym}(\mathfrak t)\).

MW prove the lemma from the identity IX.3.3 (1),
\[
\partial_U S^{\tilde G}_{\tilde M}(\exp(X)\eta,f)=\partial_U\Lambda^{\tilde G}_{\tilde M}(\exp(X)\eta,f)
-\sum_{s\ne1} i_{\tilde M}(\tilde G,\tilde G'(s))\,\tau(s;X)\,
\partial_{\Xi_1(s;U)}S^{\tilde G'_1(s)}_{\tilde M_1(s),\lambda_1(s)}(\exp(X)\eta_1(s),f^{\tilde G'_1(s)}),
\]
where \(s\) runs over \(Z(\hat M)^{\Gamma_{\mathbb R}}/Z(\hat G)^{\Gamma_{\mathbb R}}\). Here
\(\Lambda^{\tilde G}_{\tilde M}(\exp(X)\eta,f)\) is the sum of the weighted integrals
\(I^{\tilde G}_{\tilde M}\) over representatives of the \(M(\mathbb R)\)-conjugacy classes in the
stable class of \(\exp(X)\eta\). The function \(\tau(s;\cdot)\) is smooth on \(u'\) and
\(\Xi_1(s;U)\) is the transfer of \(U\); neither depends on \(f\). The argument has three steps:

1. The arguments of IX.2.1 extend IX.3.2 (4) from \(I^{\tilde G}_{\tilde M}\) to
   \(\Lambda^{\tilde G}_{\tilde M}\).
2. For \(s\ne1\), induction bounds the stable term of \(G'(s)\) by a negative power of
   \(D^{G'(s)_\eta}(X)\).
3. The roots of \(G'(s)_\eta\) are among those of \(G_\eta\), so near \(0\) the function
   \(D^{G'(s)_\eta}(X)^{-1}\) is bounded by a constant times \(D^{G_\eta}(X)^{-1}\).

## The module

The module works in coordinates \(X\in E\), a finite-dimensional real normed space standing for
\(\mathfrak t^{\theta,0}(\mathbb R)\). A root is an \(\mathbb R\)-linear form \(E\to\mathbb C\). The
set `u` is bounded, which stands for its compact closure, and `reg` is the set of \(X\) at which
the functions are considered (\(\exp(X)\eta\) strongly regular). A bound
\(|\varphi(X)|\le c\,D(X)^{-N}\) is written multiplicatively as \(|\varphi(X)|\,D(X)^N\le c\).

* `rootDiscriminant R X` is \(D_R(X)=\prod_{\alpha\in R}\|\alpha(X)\|\) for a finite set `R` of
  roots.
* `IsBoundedWithExponent u reg R N φ` says that there is `c` with
  \(\|\varphi(X)\|\,D_R(X)^N\le c\) for all \(X\in u\cap\mathrm{reg}\).
* `IsUniformlyDiscriminantBounded u reg R A` says that one exponent `N` serves for every
  function in the set `A`, each with its own constant. This is the form of IX.3.2 (4) and of
  Lemma IX.3.3, where `A` is the set of functions \(X\mapsto\partial_U(\cdots)(\exp(X)\eta,f)\)
  for a fixed \(U\) and all \(f\).
* `BoundTransferStatement` is the deduction made in each step of the induction. Suppose that
  \(\psi=\mathrm{base}-\sum_{i<n}a_i\tau_i\varphi_i\) on \(u\cap\mathrm{reg}\), where
  - `base` is bounded for `R` with exponent \(N_0\),
  - each \(\varphi_i\) is bounded with exponent \(N_i\) for a subset \(R_i\subseteq R\),
  - each \(\tau_i\) is bounded on `u`.

  Then \(\psi\) is bounded for `R` with every exponent \(N\) that is at least \(N_0\) and all the
  \(N_i\). Two facts go into this. For \(R_i\subseteq R\) one has
  \(D_R=D_{R\setminus R_i}\,D_{R_i}\), and \(D_{R\setminus R_i}\) is bounded on the bounded set
  `u`; this is the comparison of discriminants in step 3. Since \(D_R\) is bounded on `u`,
  raising an exponent keeps a bound. The factors \(\tau(s;X)\) of IX.3.3 (1) are bounded on
  \(u\) because they are smooth on \(u'\supseteq\bar u\).
* `StableRecursion E u reg` is the data of IX.3.3 (1):
  - a type `Group` of groups with a well-founded relation `smaller`, along which MW's
    induction runs;
  - for each group `H`, the finite set `roots H` (the roots of \(H_\eta\)) and a type
    `Operator H` of operators \(U\);
  - for each `H` and `U`, the sets `stable H U` and `weighted H U`, the functions
    \(X\mapsto\partial_U S^{\tilde H}_{\tilde M}(\exp(X)\eta,f)\) and
    \(X\mapsto\partial_U\Lambda^{\tilde H}_{\tilde M}(\exp(X)\eta,f)\) for all \(f\);
  - the field `recursion`. For each `H` and `U` it gives finitely many smaller groups
    \(H'_i\) whose roots lie in `roots H`, operators \(U'_i\) (the transfers
    \(\Xi_1(s;U)\)), constants \(a_i\) (the coefficients \(i_{\tilde M}(\tilde G,\tilde G'(s))\))
    and factors \(\tau_i\) bounded on `u`, none depending on \(f\). Every function in
    `stable H U` is then a function in `weighted H U` minus \(\sum_i a_i\tau_i\psi_i\), with
    \(\psi_i\) in `stable (H' i) (U' i)`.
* `StableBoundStatement` is Lemma IX.3.3 deduced from this data. Assume that, for every group
  and operator, the weighted functions are uniformly bounded for the roots of the group, as
  IX.3.2 (4) and its extension to \(\Lambda\) (step 1) give. Then so are the stable functions.
* `DiscriminantBoundStatement` is the conjunction of the two statements.

## Scope

The file defines neither the weighted orbital integrals, the stable integrals and their
endoscopic transfers, nor the endoscopic groups \(G'(s)\). It does not prove IX.3.2 (4), its
extension to \(\Lambda^{\tilde G}_{\tilde M}\) or the identity IX.3.3 (1). The bound on the
weighted functions is a hypothesis of `StableBoundStatement`, and the identity is the field
`recursion` of a `StableRecursion`; the statements concern only the deduction from them. The
file does not treat the endoscopic bound IX.3.4. It states the two results and does not prove
them.
