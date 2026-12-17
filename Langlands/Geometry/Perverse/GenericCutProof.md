# Middle truncation from cuts on nonempty opens

`Langlands.Geometry.Perverse.genericReduction` proves
[`GenericReductionStatement`](GenericCut.md), the implication
`GenericCutStatement → MiddleTruncationStatement`. The hypothesis supplies a
cut on some nonempty open for each complex and each degree on a nonempty
reduced scheme. The open can depend on both the complex and the degree.

Fix a finite field or an algebraic closure of a finite field $F$, a prime
$\ell$ different from its characteristic, a finite type $F$-scheme $X$ and
an integer $n$. We use [open and closed gluing](OpenClosedCutProof.md) twice
in the argument, first in the induction step and finally to pass from the
reduction to $X$.

## Induction on closed images

Since $X$ is noetherian, strict inclusion on its closed subsets is well
founded. For each closed subset $W\subseteq X$, `reducedCuts` proves that
for every closed immersion $f:Y\to X$ with $Y$ reduced and image $W$,
**every** bounded constructible complex on $Y$ has a cut at $n$. This
quantifier allows gluing to use the induction hypothesis on the restriction
of a new complex formed in the first step of the gluing construction.

If $Y$ is empty, `hasMiddleCut_of_empty` takes the distinguished triangle
$$
 K\xrightarrow{1}K\to 0\to K[1].
$$
There are no points at which to test the upper bound on $K$, and every map
to the zero object vanishes, giving the lower bound.

Otherwise fix $K$ on $Y$. Apply `GenericCutStatement` over $F$ using the
composite structure map of $Y$ to obtain a nonempty open $U\subseteq Y$
and a cut of $K|_U$. The lemma `reducedComplement` takes the subscheme
$i:Z\hookrightarrow Y$ defined by the vanishing ideal of $Y\setminus U$.
Its image is that complement, and the WeilConjectures instance
`Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal` gives reducedness.

The image of $f\circ i$ lies strictly inside $W$. Indeed, choose $y\in U$.
If $f(y)=f(i(z))$, injectivity of $f$ would give $y=i(z)$, contradicting
disjointness. This is `closedRange_lt`. Thus even an open that misses some
irreducible components suffices. The induction hypothesis applied to
$f\circ i$ supplies cuts for all complexes on $Z$, so `openClosedCut`
gives the cut for $K$ on $Y$.

## Passage to the original scheme

Apply `reducedComplement` to the empty open of $X$. The resulting reduced
closed subscheme has image all of $X$, so `reducedCuts` supplies every cut
at $n$ on it. The empty open has the required cut by `hasMiddleCut_of_empty`.
One final application of `openClosedCut` gives the triangle on $X$, including
when $X$ is nonreduced, empty or nonseparated.
