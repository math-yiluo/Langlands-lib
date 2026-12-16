# Supercuspidal auxiliary representations with trivial central character

`kpWildAuxiliary` proves `KPWildAuxiliaryStatement`. For every nonarchimedean
local field $F$ of characteristic zero and every $m>0$, there is an irreducible
smooth supercuspidal representation of $\mathrm{GL}_{m+1}(F)$ which is
square-integrable modulo the centre and on which all scalar matrices act
trivially. `KPTraceCoverData.exists_trivial_component` combines it with a
local splitting at any finite place to give an adelic comparison component
with trivial scalar character. In particular this works at places dividing
the degree of the cover. The construction concerns the linear representation
and does not assert matching of test functions at these places.

## Proof

Use the selection test from `Langlands.Representation.AffineGeneric.SelectionTest`.
Choose a uniformizer, a nontrivial additive character of the residue field and
a nonzero parameter $A$ with nonvanishing Kloosterman sum. Choose $\gamma$ in
the pro-unipotent Iwahori radical $I^+$ with cyclic coordinate product $A$.
It is regular semisimple. The orbital integral of the test at $\gamma$ is
nonzero for compatible measures, supplied by `orbitalMeasureExistence` for
the identity extension.

To prescribe the central character we compute the average of this orbital
integral over central translates of the test. Write $p$ for the residue
characteristic. If $z$ is central and $z x^{-1}\gamma x\in I^+$, the
$p^j$-th powers of both $z x^{-1}\gamma x$ and $x^{-1}\gamma x$ tend to
one by `kpAffine_tendsto` and conjugation. Taking their quotient shows that
$z^{p^j}\in I^+$ for large $j$. For $z=aI$, both $a^{p^j}$ and $a^{-p^j}$
are therefore congruent to one modulo the maximal ideal. The corresponding
bases are integral by the valuation bound, and injectivity of Frobenius on
the residue field gives the same congruences for $a$ and $a^{-1}$. Hence
$z\in I^+$.

For $z\in Z\cap I^+$, all cyclic coordinates of $z$ vanish since the cyclic
successor of each index is distinct from it in rank at least two. Thus
multiplication by $z$ preserves membership in $I^+$ and the coordinates
there. On the orbit of $\gamma$, the test is one inside $I^+$ by invariance
of the coordinate product under the relevant conjugations, and zero outside.
The translated orbital integral is consequently the original one times the
indicator of $Z\cap I^+$. This compact open subgroup has finite positive
Haar measure, so the central average is nonzero.

Apply `centralAverage_orbitalIntegral_eq_zero_of_temperedTraces` by
contraposition with the trivial character. The resulting irreducible
admissible tempered representation has nonzero trace on the selection test,
which forces supercuspidality. A real power twist is square-integrable
modulo the centre, and the unitary central character implies square
integrability modulo the centre of the original representation.

## Origin

This is an internal application of affine generic selection and the
fixed-central-character orbital density theorem to the auxiliary places
of the metaplectic trace comparison. The central translation calculation
removes any condition on the residue characteristic relative to the cover.
