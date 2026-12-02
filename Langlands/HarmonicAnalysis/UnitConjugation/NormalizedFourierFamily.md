# Uniform coefficients on compact Fourier test regions

Let \(F\) be a characteristic-zero nonarchimedean local field and \(A\) a
finite-dimensional semisimple \(F\)-algebra with its module topology and Borel
measurable structure. The Fourier transform uses a continuous nontrivial
unitary additive character of \(F\), a symmetric nondegenerate \(F\)-bilinear
form on \(A\), and an additive Haar measure on \(A\).

`UniformCompactFourierExpansionStatement` concerns a family \(T_i\) of
distributions invariant under conjugation by \(A^\times\) and supported in
the closure of the saturation of a common compact set \(\omega\). Assume
that \(T_i(f)\) is bounded in \(i\) for each Schwartz–Bruhat test \(f\).
For any compact \(K\subseteq A\) there are finitely many indices
\(j_1,\ldots,j_n\) and coefficients \(a_{ik}\) such that
\[
  \widehat T_i(f)=\sum_{k=1}^n a_{ik}\,\widehat T_{j_k}(f)
  \qquad (\operatorname{supp}f\subseteq K).
\]
One bound for \(|a_{ik}|\) works for all \(i\) and \(k\).

In `exists_uniform_fourier_expansion`, the annihilator of \(K\) for the pairing
character is an open additive subgroup. The Fourier transform of every test
supported in \(K\) is invariant under translation by that subgroup. On subgroup
invariant tests, `lieAlgebraHoweFiniteness` places the restricted family in a
finite-dimensional space. Choose a basis of its span from among the restricted
family. Each coordinate functional on that span is evaluation at a test,
by surjectivity of the flipped inclusion into the algebraic dual. The family
bound at these finitely many tests bounds the coordinates. Evaluating the basis
expansion at the transform of \(f\) gives the formula.

The argument isolates the use of Howe finiteness and bounded basis coefficients
in Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups*, notes by DeBacker and Sally, AMS, 1999, Lemma 7.11 and its proof,
printed pp. 46–47. There the family consists of normalized regular orbital
integrals. Here pointwise boundedness on tests is a hypothesis, and the conclusion
is a distribution identity on tests supported in \(K\).
