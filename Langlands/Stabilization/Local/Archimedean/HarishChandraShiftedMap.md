# A family of maps of Harish-Chandra type and the enveloping filtration

Let \(\mathfrak g\) be a complex Lie algebra with enveloping algebra
\(U = U(\mathfrak g)\) and degree filtration \(U_0 \subseteq U_1 \subseteq
\cdots\) (`degreeFiltration ℂ L`). Let \(\mathfrak h\) be a Lie subalgebra
and \(Q\) a subspace of \(\mathfrak g\). The module generalizes the map
\(\Gamma_\sigma\) of `HarishChandraMap.lean` (Moeglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, IX.1.4–1.5). It then
compares the enveloping filtration with the images of a family of such
maps. The module `HarishChandraPolyPreimage` uses the comparison to
construct preimages depending polynomially on the parameter. This route
to the coefficients of \(\Gamma_\sigma\) is not the argument of Moeglin
and Waldspurger.

## The maps

- `hcMapOf H Q φ`: for a linear map \(\varphi : Q \to \operatorname{End}(U)\),
  this is the linear map \(T(Q) \otimes S(\mathfrak h) \to U\) with
  \[
    X_1 \otimes \cdots \otimes X_a \otimes m \;\longmapsto\;
    \varphi(X_1) \circ \cdots \circ \varphi(X_a)\,\bigl(\tilde m\bigr),
  \]
  where \(\tilde m\) is the image of \(m\) under `cartanEnveloping H`.
  `hcSymMapOf H Q φ` is its restriction to `symmetricTensors Q ⊗ Sym(𝔥)`.
  For \(Q = \mathfrak q\) (`rootSubmodule H`) and \(\varphi(X) = R_{\sigma X} -
  L_X\) these are `harishChandraMap H σ` and `symmetricHarishChandraMap H σ`.
  Both equalities hold by definition (`harishChandraMap_eq_hcMapOf`,
  `symmetricHarishChandraMap_eq_hcSymMapOf`).
- `hcOperator Q B`: for a linear map \(B : Q \to \mathfrak g\), this is the
  family of operators
  \[
    y \;\longmapsto\; R_y - \operatorname{ad}_{B y},\qquad
    u \mapsto u\,y - (B y\, u - u\, B y)
  \]
  (`hcOperator_apply`). Write \(\Gamma_B\) for
  `hcSymMapOf H Q (hcOperator Q B)`. If \(\sigma(B y) - B y = y\) for all
  \(y \in Q\), then \(\varphi(B y) = R_{\sigma B y} - L_{B y}\) equals
  \(R_y - \operatorname{ad}_{B y}\). The module
  `HarishChandraExpansionFamily` deduces \(\Gamma_\sigma \circ (T(B) \otimes
  1) = \Gamma_B\) on symmetric tensors. This module does not use \(\sigma\).
- `symPow Q y p`: the symmetric tensor \(y^{\otimes p}\).
  `hcSymMapOf_symPow_tmul`: \(\Gamma(y^{\otimes p} \otimes m) =
  \varphi(y)^p\,\tilde m\). For \(B = 0\) the operator is right
  multiplication by \(y\), so \(\Gamma_0(y^{\otimes p} \otimes m) = \tilde m\,
  y^p\) (`hcOperator_zero_pow_apply`).
- `boundedSym H Q N`: the span of the elements \(y^{\otimes p} \otimes h_1
  \cdots h_l\) with \(y \in Q\), \(h_i \in \mathfrak h\) and \(p + l \le N\).

## Results

1. `factorial_smul_word_sub_sum_pow_mem` (polarization in \(U\)): for
   \(x_1, \dots, x_d \in \mathfrak g\),
   \[
     d!\, x_1 \cdots x_d \;-\; \sum_{T \subseteq \{1,\dots,d\}}
     (-1)^{d - |T|} \Bigl(\sum_{i \in T} x_i\Bigr)^d \;\in\; U_{d-1}.
   \]
   The noncommutative polarization identity `sum_perm_prod_eq` of
   `Langlands.Algebra.NoncommutativePolarization` writes the sum as
   \(\sum_{\pi \in S_d} x_{\pi(1)} \cdots x_{\pi(d)}\). Each permuted word
   differs from \(x_1 \cdots x_d\) by an element of \(U_{d-1}\)
   (`word_sub_word_mem_of_perm`).
   `word_sub_polarAvg_mem` is the same statement divided by \(d!\), with
   `polarAvg` the averaged sum of powers.
2. `hcOperator_pow_mem`: if \(u \in U_n\), then \((R_y -
   \operatorname{ad}_{B y})^p u \in U_{n+p}\). `hcOperator_pow_sub_mem`:
   \((R_y - \operatorname{ad}_{B y})^{k+1} u - u\, y^{k+1} \in U_{n+k}\).
   Both are proved by induction on the exponent. Right multiplication by
   \(y\) raises the degree by one, and a commutator with \(B y\) does not
   raise it (`commutator_mem_degreeFiltration`). For the difference, write
   the \((k+1)\)-st step as (difference at step \(k\))\(\cdot y\) minus a
   commutator of \(B y\).
3. `hcSymMapOf_mem`: \(\Gamma_B\) maps `boundedSym N` into \(U_N\).
   `hcSymMapOf_sub_mem`: \(\Gamma_B(s) - \Gamma_0(s) \in U_{N-1}\) for \(s\) in
   `boundedSym N`. On the generators these are item 2 with \(u = \tilde m\).
   By `cartanEnveloping_listProd_mem`, \(\tilde m = \widetilde{h_1 \cdots h_l}\)
   lies in \(U_l\).
4. `degreeFiltration_le_map_sup`: if \(Q \cup \mathfrak h\) spans
   \(\mathfrak g\), then
   \[
     U_N \;\le\; \Gamma_0(\texttt{boundedSym}\ N) + U_{N-1}.
   \]
   By `span_boundedWords_eq_degreeFiltration`, \(U_N\) is spanned by the
   words of length at most \(N\) in letters from \(Q \cup \mathfrak h\).
   Words of length less than \(N\) lie in \(U_{N-1}\). For a word of
   length \(N\), moving its \(\mathfrak h\)-letters to the front changes it
   by an element of \(U_{N-1}\) (`word_sub_word_mem_of_perm`). This gives
   \(h_1 \cdots h_l\, y_1 \cdots y_d\) with \(l + d = N\). By
   `word_mem_map_sup`, this product agrees modulo \(U_{N-1}\) with
   \[
     \tilde m \cdot \frac1{d!}\sum_T (-1)^{d-|T|}\Bigl(\sum_{i\in T}
     y_i\Bigr)^d \;=\; \Gamma_0\Bigl(\frac1{d!}\sum_T (-1)^{d-|T|}
     \Bigl(\sum_{i\in T} y_i\Bigr)^{\otimes d} \otimes h_1\cdots h_l\Bigr),
   \]
   where \(m = h_1 \cdots h_l \in S(\mathfrak h)\). Here
   `symmetricAlgebraSymmetrize_prod_sub_word_mem` compares \(\tilde m\) with
   the word \(h_1 \cdots h_l\), and item 1 compares the averaged powers with
   \(y_1 \cdots y_d\). The two errors combine by `mul_sub_mul_mem`: if
   \(a - a' \in U_{i-1}\) and \(b - b' \in U_{j-1}\), with \(a' \in U_i\),
   \(b \in U_j\), and equality in degree \(0\), then \(ab - a'b' \in
   U_{i+j-1}\).
