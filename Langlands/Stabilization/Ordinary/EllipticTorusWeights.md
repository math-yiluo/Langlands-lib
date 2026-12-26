# Weights of diagonalized matrix tori

The module `Langlands.Stabilization.Ordinary.EllipticTorusWeights` collects elementary facts about
subgroups $T\subseteq\mathrm{GL}_n(\mathbb C)$ that become diagonal after conjugation by a fixed
matrix $p$. They are used for the [elliptic configurations](EllipticConfigurations.md) behind the
[proof of the reduction of the finiteness of $\mathcal E_{\mathrm{ell}}(G,V)$](EllipticFinitenessReductionProof.md).
All declarations are in the namespace `Langlands.Stabilization.Ordinary.EllipticTorus`.

## Weights and commutation

* `weight p g i` is the $i$-th diagonal entry of $pgp^{-1}$, and `diagUnit d` is the invertible
  diagonal matrix with diagonal entries $d_i$.
* `commute_diag_iff` and `commute_iff_of_diag`: a matrix $g$ commutes with an element $t$ such that
  $ptp^{-1}=\mathrm{diag}(d)$ if and only if $d_i=d_j$ whenever $(pgp^{-1})_{ij}\neq0$.

## Diagonalized tori

`IsTorusData T p a`, for $a:\{1,\dots,n\}\times\{1,\dots,r\}\to\mathbb Z$, says that $g\in T$ exactly
when $pgp^{-1}=\mathrm{diag}\bigl(\prod_k t_k^{a_{ik}}\bigr)_i$ for some $t\in(\mathbb C^\times)^r$.
This is the condition inside `Langlands.Stabilization.StandardModel.IsMatrixTorus`
([page](../StandardModel/MatrixTorusConjugacy.md)), which is `∃ r p a, IsTorusData T p a` by
definition. For such data:

* `IsTorusData.diag`, `weight_ne_zero`, `weight_mul`, `weight_inv`, `weight_pow`, `eq_of_weight`:
  elements of $T$ are diagonal after conjugation by $p$, with nonzero weights that are
  multiplicative, and are determined by their weights.
* `IsTorusData.commute_iff`: $x$ commutes with $t\in T$ if and only if the weights of $t$ agree
  along the nonzero entries of $pxp^{-1}$; `IsTorusData.mul_comm` shows that $T$ is commutative.
* `IsTorusData.weight_conj`: conjugation by an element $g$ of the normalizer of $T$ permutes the
  weights along the nonzero entries of $pgp^{-1}$.
* `exists_perm_ne_zero`: every invertible matrix has nonzero entries along the graph of some
  permutation (from the Leibniz expansion of the determinant).
* `IsTorusData.normalizerMonoidHom_eq` and `IsTorusData.finite_range_normalizerMonoidHom`: two
  normalizing elements sharing such a permutation pattern induce the same automorphism of $T$, so
  conjugation by the normalizer of $T$ induces only finitely many automorphisms of $T$: the range
  of `normalizerMonoidHom` lies in the image of a map defined on the permutations of
  $\{1,\dots,n\}$.

## Characters and identity components

For a free $\mathbb Z$-module $X$ with a finite basis $b$, characters $\chi:X\to\mathbb C^\times$ are handled
through `Langlands.Stabilization.Elliptic.DualRealization.charOfBasis` and `char_apply_eq_prod`
([page](../Elliptic/DualRealization/MatrixTorus.md)).

* `char_ext`: characters agreeing on a basis are equal.
* `exists_char_path`: there is a family $\Psi_c$ ($c\in\mathbb R$) of characters with $\Psi_0=1$,
  $\Psi_1=\chi$, all trivial on the basis vectors on which $\chi$ is trivial, and with
  $c\mapsto\Psi_c(x)$ continuous for every $x$. It is built from $c\mapsto\exp(c\log\chi(b_i))$ on
  the remaining basis vectors.
* `exists_pow_char_path`: for a submodule $N\subseteq X$ there is $k>0$ such that, for every
  character $\chi$ trivial on $N$, the character $\chi^k$ is joined to $1$ by such a family of
  characters trivial on $N$. The proof uses the Smith normal form of $N$ (`Submodule.smithNormalForm`):
  in an adapted basis, $N$ is spanned by multiples $a_l b'_{f(l)}$, and $k=\prod_l|a_l|$ kills the
  values of $\chi$ on the $b'_{f(l)}$.

For a diagonalized torus, `torusElt p a χ` is the element $p^{-1}\,\mathrm{diag}(\chi(a_i))\,p$
of $T$ (`IsTorusData.torusElt_mem`); every element of $T$ has this form
(`IsTorusData.exists_torusElt`), and `continuous_torusElt` transfers continuity from characters to
these elements. Hence:

* `IsTorusData.mem_connectedComponentIn`: $T$ is connected (each element is joined to $1$ inside $T$).
* `weightEqSet T p E` is the set of $t\in T$ with $\mathrm{weight}(t)_i=\mathrm{weight}(t)_j$ for all
  $(i,j)\in E$. `IsTorusData.exists_pow_mem_connectedComponentIn` gives $k>0$ with
  $t^{km}$ in the identity component of `weightEqSet T p E` for all $t$ in it and all $m$: apply
  `exists_pow_char_path` to the span of the vectors $a_i-a_j$, $(i,j)\in E$.
* `IsTorusData.exists_pow_mem_connectedComponentIn_uniform`: one exponent $K>0$ works for all the
  finitely many sets $E$ (the product of the exponents).

## Conjugation

* `mem_map_conj`: $y\in xGx^{-1}$ if and only if $x^{-1}yx\in G$, for the image of $G$ under
  `MulAut.conj x`.
* `Algebraic.map_conj`: conjugates of Zariski-closed subgroups (`Algebraic`,
  [page](../StandardModel/SigmaData.md)) are Zariski closed: a polynomial $q$ vanishing on $G$
  gives, after the linear substitution $g\mapsto x^{-1}gx$ of the entries (`MvPolynomial.bind₁`),
  a polynomial vanishing on $xGx^{-1}$; if $y$ lies in the Zariski closure of $xGx^{-1}$, then $q$
  vanishes at $x^{-1}yx$, so $x^{-1}yx\in G$.
* `IsMatrixTorus.map_conj`, `map_conj_map_conj_inv` and `IsMaximalMatrixTorus.map_conj`:
  conjugation preserves matrix tori and maximal matrix tori of a subgroup.
