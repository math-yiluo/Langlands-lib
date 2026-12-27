# Descent of orbital averages from compact input tests

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.2.2, pp. 957–958, give two unnumbered central integrals
after (1). The first takes a compact lift to a compact test modulo the
center. The second averages the output of an almost compact operator.
On p. 958, in the paragraph following the remark, they use VIII.1.6(4)
to remove the dependence on the lift. This module derives the ordinary
group version for operators given through their orbital values. The
estimate concerns the quotient of local heights in Arthur, *A stable
trace formula III*, §4, proof of Lemma 4.3, pp. 56–57.

## Input and output

Take totally disconnected locally compact Hausdorff groups $G,M$ with
closed central subgroups $C,Z$, smooth unitary characters $\chi,\omega$
and Haar measures $dc,dz$ on the subgroups. The two copies of a central
element are related by a function $r:C\to Z$ satisfying
$\omega(r(c))=\chi(c)$. The argument only uses this pointwise data.
Assume a height and orbital chart on $M$ with `OrbitalTranslation`,
compact central height fibres, and a height projection $q$ with fibres
the cosets of the central periods.

The ordinary operator $A$ is linear on compact locally constant tests
on $G$. Its values are almost compact orbital classes on $M$ admitting
a compact representative separately on each such coset. Write $a_f(i)$
for evaluation of $Af$ at the orbital index $i$. Assume
$$
a_{L_c f}(r(c)\cdot i)=a_f(i),\qquad L_c f(x)=f(c^{-1}x).
$$
Then `descendOrbital` is a linear map on `CentralCharacterTest C χ`
with values in central orbital classes. For **every** compact lift $f$
of $F$, `eval_descendOrbital` gives
$$
F(x)=\int_C\chi(c) f(cx)\,dc,\qquad
(\overline A F)(i)=\int_Z\omega(z)a_f(z\cdot i)\,dz.
$$
Both central tests transform by the inverse of the indicated character.

## Proof and scope

`OrbitalTranslation.eval_mul` proves composition of translations after
evaluation. The heights agree by additivity, and translating a compact
slice twice is translation by the product. This suffices even when the
index set itself is given only a scalar multiplication. For a translated
output, change variables $w\mapsto zw$ in the central integral and use
composition to extract $\omega(z)$ (`orbitalPeriodization_translate`).
Consequently the averaged operator on compact inputs satisfies the
relations in `CentralCoinvariants`. Applying `descendCentral` gives the
map and the formula on any lift.

`descendOrbital_rescale` proves invariance when both central Haar measures
are multiplied by the same factor, holding $A$ fixed. Both averaging maps
scale by that factor, so the assertion follows by surjectivity of the
rescaled input average. This only addresses the central Haar factors in
the source's measure convention. It does not treat changes in the ambient
group measures or their measure lines.

For a discrete lattice in a finite-dimensional normed real space, assume
that $Af$ belongs to `heightClasses` for all compact $f$ and a specified
family of linear forms. `rapid_descendOrbital` takes a compact lift and
applies `rapid_orbitalPeriodization`, obtaining rapid decrease for matching
forms on the quotient by central periods with any section. Verification
of the ordinary operator hypotheses for a particular weighted character
construction is separate.
