# Right insertion at a compact open level

This module derives the input-side form of `HasKPTestProduct.level_action`. It applies to product formulas for full central averages pulled back along a continuous surjective homomorphism from a restricted product.

`kpRightConvolution` integrates $a(x)b(gx^{-1})$ in $x$. The definition permits a left factor $b$ with noncompact support, such as a full central average.

Write $C$ for the local central average with character $\omega$ and $e_J$ for the Haar-normalized indicator of a compact open subgroup. For a two-sided Haar measure the local identity `centerAverage_convolution_right` is
\[
 C(b*a)(g)=\int a(x)C(b)(gx^{-1})\,d\mu(x).
\]
For Schwartz–Bruhat tests the proof changes variables by left translation and inversion, then interchanges the central and local integrals. The joint support satisfies $x\in\operatorname{tsupp} a$ and $zg\in(\operatorname{tsupp} b)(\operatorname{tsupp} a)$, giving compactness. For left $J$-invariant $a$, `normalizedIndicator_mul_of_leftInvariant` gives $e_J*a=a$. Thus the central average of $a$ is obtained by right convolution of `kpFullLevel` with $a$.

`HasKPTestProduct.rightTranslate` carries right convolution to one local factor by isolating that factor in each sufficiently large finite product. The theorem `right_action` uses surjectivity and `integral_cut_eq_of_full_eq` to identify the resulting operator for any representative with the same full average, central Haar measure and central character. It assumes trivial action on the central subgroup used to define the cutoff. By `rightTranslate_action`, replacing $C(e_J)$ by $C(a)$ at a single place gives
\[
 T_s y = \int a(x) T_t(R(j(x)) y)\,d\mu(x)
\]
where $j$ is the single-place insertion and $T$ integrates the cutoff test against the representation with a two-sided global Haar measure. This is `HasKPTestProduct.level_right_action`.
