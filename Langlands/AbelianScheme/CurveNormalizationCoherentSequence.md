# The coherent normalization quotient

For a finite morphism $\nu:Y\to X$, `coherentNormalizationQuotient` is the
cokernel of $\mathcal O_X\to\nu_*\mathcal O_Y$. If $X$ is a curve over an
algebraically closed field and the map is an isomorphism on sections over
opens in a dense open $V$, restriction of the cokernel to $V$ is zero. Its
stalk support lies in the finite closed complement of $V$.

Suppose $X$ is proper over a field, $\nu$ is finite and
scheme-theoretically dominant, and the quotient has finite closed
support. The structure map is a monomorphism and the quotient has
vanishing first cohomology. Properness supplies finite-dimensional
cohomology of the structure modules, and affine pushforward identifies
the cohomology of $\nu_*\mathcal O_Y$ with the cohomology of $\mathcal O_Y$.
The dimension identity in `coherentNormalization_arithmeticGenus_formula`
is the rank-nullity consequence of the five terms in degrees zero and one,
under the hypotheses of this paragraph. The short exact normalization
sequence and its long exact cohomology sequence are those in the proof of
[Stacks Project, Algebraic Curves, Lemma 18.4, Tag 0CE4](https://stacks.math.columbia.edu/tag/0CE4).
Vanishing of higher cohomology for a sheaf supported in finitely many
closed points is used as in the proof of
[Stacks Project, Algebraic Curves, Lemma 18.3, Tag 0CE3](https://stacks.math.columbia.edu/tag/0CE3).

On an affine chart, `nonempty_sectionsQuotientLinearEquiv_of_isAffine`
identifies sections of a quotient in a short exact sequence with the
quotient of sections. The needed first cohomology vanishes on the
quasi-coherent kernel, and the degree-zero comparison takes the resulting
cohomology sequence to the ordinary section maps.
