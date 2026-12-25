# Comparing a principal standard lift with its other realizations

`Langlands.Endoscopy.Tempered.standardLiftSource` proves
`StandardLiftSourceStatement`. The argument separates the identification
of the representation from the determination of its extension.

The block inequality in `standardDescent` allows us to invoke
`TemperedStandardLiftBelow` at $x$. Use its chart $e$, take for $\mu$ the
image of the datum's Haar measure under $e^{-1}$ (so that $e_*\mu$ is that
Haar measure again), and use `glTwist_one` to compare the two
descriptions of the pinned involution. Denote the resulting representation
by $I$, its Whittaker functional by $\Omega$ and its normalized twist by $T$.

Both general linear parameter realizations give automorphic objects. To
identify their classes, take a conjugator of the two Arthur representatives
of $x$ and restrict it to the subgroup with last coordinate $1$. For an
ordinary key the map `CoTempered.ground` is surjective, since the unitary
case is excluded by `field_eq` and the map is the identity in the other
cases. Thus the same conjugator identifies the two local L-parameters on
the whole Weil group. Applying the correspondence and
`automorphicClassOf_eq_iff` gives an equivalence $b_0:\pi\to I$.
Irreducibility and admissibility pass through the equivalences.

Write the positive degree as a successor and identify the entrywise
character with the standard one. By `multiplicityOne` and $T$'s nonzero
functional, every Whittaker functional of $I$ is a multiple of $\Omega$.
Transport the line to $\pi$ by `functionalsCongr`. Taking $b_0^{-1}$ as
quotient map supplies the principal branch of `IsBlockCharacterSource`.

For each $b:\pi\to I$ use `principalBlock` with quotient map $b^{-1}$.
Its compatibility equation follows by cancellation of $b$ with $b^{-1}$
and the formula for the table extension. This yields an extension fixing
the functionals of $\pi$ and giving the principal matched values by ECR1.
`principalMatch_total` supplies a value for every source test. Hence any
two extensions giving those values have equal twisted distributions.
Apply `extensionDetermination` to a singleton of weight one, with all
tests and with the pinned involution of period dividing two. This gives
uniqueness and identifies the extension obtained through every $b$ with
the one obtained through $b_0$.

Finally `modelEquiv` gives injectivity of the coefficient map of $\Omega$
on $I$. Therefore `WhittakerTwist.involutive` gives $T^2=1$. Transporting
this equality through $b_0$ proves the square identity on $\pi$.
