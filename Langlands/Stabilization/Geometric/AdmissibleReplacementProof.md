# Constructing an admissible replacement

`admissibleReplacement` proves `AdmissibleReplacementStatement`. It
addresses the admissible tests in Arthur, *A stable trace formula I.
General expansions*, §§1, 7, in the setting of Lemma 7.2 on p. 96. The
cutoff comes from `admissiblePolynomialCut`, the proof of
`AdmissiblePolynomialCutStatement` in the module
`Langlands.Stabilization.Geometric.AdmissiblePolynomialCutProof`.

Fix a test $f$ and a finite place $v$ in $S$. For each coefficient
index, continuity on the height domain maps a compact set of
representatives for the support into a compact set of coefficient
vectors. Invariance under the central torus extends these bounds to
the entire support. At $v$ the degree is bounded by the maximum over
the finitely many components of the degree at the identity, since a
characteristic polynomial has degree equal to the dimension.

Only finitely many of the specified parts meet the support of $f$.
Choose a global polynomial for each such part. Admissibility asks that
$S$ contain the archimedean places, which holds for the test space, and
imposes a condition on each global polynomial separately. So the
localizations of the chosen polynomials form an admissible set, because
each singleton is admissible. Apply `admissiblePolynomialCut` to this
family and the Weyl tuples on the support of $f$. It supplies a clopen
set $U$ of coefficient sequences at $v$ retaining the chosen polynomials
and making the retained tuples admissible.

Multiply $f$ by the indicator of the inverse image of $U$ to obtain
$g$; the cutoff hypothesis places $g$ in the test space. The inverse
image and its complement are closed, so the supports of $g$ and of
$f-g$ lie in the support of $f$ over $U$ and over its complement
respectively. Hence the Weyl tuples on the support of $g$ are retained
tuples and $g$ is admissible. On the locus of a specified part meeting
the support of $f$ the Weyl tuple is the localization of the chosen
polynomial, whose coefficient sequence at $v$ lies in $U$. Thus the
support of $f-g$ misses every specified locus.

By the fibre kernel hypothesis, a test is stably null exactly when it
is annihilated by a family of forms, each vanishing on the tests whose
support misses one fibre of the coefficient map at $v$. If that fibre
lies over a point of $U$, the support of $f-g$ misses it, so the form
takes the same value on $g$ as on $f$. Otherwise the support of $g$
misses it and the form vanishes on $g$. Hence $g$ is stably null if $f$
is.

For the Hecke tests, `hecke_compactModTorus` gives compactness modulo
the torus. The unipotent localization hypothesis supplies the cutoffs
at $v$ and turns stable orbital kernels at $v$ into stable fibre
kernels. The regular normalization identifies the stably null tests
with the common kernel of the strongly regular stable orbital sums
(`RegularNormalization.kernel`), and `stableOrbitalKernels_of_regular`
turns this into stable orbital kernels at $v$. The general case then
applies.
