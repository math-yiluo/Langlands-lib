# Change of basis for local L- and A-parameters

`Langlands.Endoscopy.Parameter.parameterConjugation` proves
[`ParameterConjugationStatement`](ParameterConjugationStatement.md).
Suppose two homomorphisms from the same local source satisfy
$g\rho(x)=\rho'(x)g$ for every $x$, with a single
$g\in\mathrm{GL}_N(\mathbb C)$. Each parameter condition in
[`LocalGL`](LocalGL.md) has the same truth value for both homomorphisms.
This justifies using the GL tests on equivalence classes as in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.5, pp. 19–20
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

## The Weil restriction

Write $r,r'$ for the restrictions to $W$. For each $w$, the linear
equivalence $T$ associated to $g$ intertwines the linear operators
associated to $r(w)$ and $r'(w)$. In `weil_tests_iff`, `Matrix.toLin'_mul`
turns the two matrix products into compositions of linear maps.
`LinearEquiv.isSemisimple_iff` then gives the equivalence of semisimplicity
for these two operators. Quantifying over $w$ gives `SemisimpleOnWeil`.

Left translation by $g$ followed by right translation by $g^{-1}$ gives a
homeomorphism $e$ of the matrix group with $r'=e\circ r$. Thus $r$ is
continuous exactly when $r'$ is. Moreover,

$$
\overline{r'(W)}=e\bigl(\overline{r(W)}\bigr).
$$

A homeomorphism preserves and reflects compactness, giving the equivalence
for `BoundedOnWeil`. These arguments use only the topology on $W$ and
require no compatibility of that topology with multiplication.

## Polynomial entries

Suppose the $(k,\ell)$ entry of the restriction to the special linear
factors is given by the polynomial $p_{k\ell}$ in their coordinates.
For the $(i,j)$ entry of the conjugate, `polynomialEntries_conj` chooses

$$
q_{ij}=\sum_{\ell}\left(\sum_k g_{ik}p_{k\ell}\right)(g^{-1})_{\ell j}.
$$

The matrix coefficients of $g$ and $g^{-1}$ enter as constant polynomials.
Evaluation preserves sums and products, so this gives precisely the entry
of $g\rho(x)g^{-1}$. Applying the construction with $g^{-1}$ proves the
converse. The argument also covers $N=0$, when there are no entries to test.

For `AlgebraicL` the coordinates are `entries d` of the Deligne argument.
For `AlgebraicA` the proof takes a pair $(d,a)$ and uses `jointEntries d a`,
so the witnesses are polynomials in both sets of coordinates together.
At an archimedean place `deligneIn` is trivial, and the same proof applies.
Finally the semisimplicity, continuity and algebraicity equivalences give
those for `IsL` and `IsRepresentation`. Combining `IsRepresentation` with
compactness of the Weil image closure gives the equivalence for `IsA`.
