# Finite compact types and unstable interpolation

`FiniteTypeInterpolationStatement` isolates the projection argument in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.6,
lemmas bis and ter, printed pp. 1073–1074 (PDF pp. 513–514).

Write $G$ and $M$ for the two invariant test spaces, $R$ for the constant term,
and $L_j(z)$, $j\in J$, for the evaluations against a **finite family** of
twisted tempered distributions on the Levi. Assume that for each imaginary generic $z$ and
$\varphi\in M$ some $g\in G$ satisfies
$$
L_j(z)(Rg)=L_j(z)(\varphi)\qquad\text{for every }j.
$$
The sets `imag` and `generic` are arbitrary. In IX.5.6 the latter is the complement
of a finite union of proper affine subspaces invariant under central translations.
The statement preserves the given set of twists. It does not construct the
exceptional subspaces or reduce the distributions to induced spectral samples.

The spectral data use `Langlands.Endoscopy.Archimedean.CompactTransfer.Spectrum`.
In the application a point records a Levi, a basis element and a twist, and its
label is the **ambient spectral type**. The transform on the invariant test
space is assumed injective. Its image incorporates Weyl invariance as in
IX.5.6 (1), p. 1071. Two hypotheses concern this image.

* `AllowsCuts` requires that retaining all coordinates with labels in a finite
  set, and setting the others to zero, gives another transform. Labels are
  chosen so that each such projection respects the Weyl action. For the
  formulation using the product of the Levi spaces see `PW.WeylTruncationStatement`.
* `TypeComparison` compares finite sets of compact types with finite sets of
  spectral types in both directions. Only the second inclusion is needed here.
  For a given finite set of labels, every **transform in the image** supported
  on those labels has a representative in `types Ω` for one finite $\Omega$.
  These hypotheses do not require arbitrary coordinate families to be realized.

For each $j$, assume $L_j(z)\circ R$ depends on the values at only a finite set
of labels, uniformly in the imaginary twist. Along with the two hypotheses
above this abstracts the projection argument using Renard's and Delorme–Mezo's
theorems in the proof of lemma bis. Since $J$ is finite, the union of the
controlling sets over $j\in J$ is finite. Cutting to that union gives one
finite $\Omega$ for all $z$ and $\varphi$.

For lemma ter in the quasi-split inner case, $U$ models projection to the
unstable summand of IV.2.3 transported to the invariant tests. Assume that it
preserves each spectral support bound, its image maps to zero in the stable
quotient $q$, and the specified evaluations are unchanged under $U$ (the input
from instability of the elliptic distributions). Then the same $\Omega$ works
with $qg=0$. Only these properties of the endomorphism $U$ are needed. The
statement does not construct the splitting, prove the support compatibility,
or identify the invariant transform image.
