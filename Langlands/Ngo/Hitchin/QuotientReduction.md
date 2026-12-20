# Torsors of the kernel and right exactness on components

Let $H\xrightarrow{f}J\xrightarrow{q}K$ be group schemes on a scheme $S$.
Assume that $f$ is a monomorphism on underlying schemes over $S$, that
$H$ is smooth and $K$ flat and locally of finite presentation, and that
`RelativeRoot.IsFppfQuotient` holds for $q$ with subgroup the range of $f$.
In particular the range on each test is exactly the kernel on that test.

For a $J$-torsor $P$ with map $a$ along $q$ to the trivial $K$-torsor,
`Along.kernelFrame` constructs the $H$-torsor cut out by $a(x)=1$.
Over an fppf cover of $P$, lift $a$ to a point $g$ of $J$. Translation
of the tautological point by $g^{-1}$ solves the equation. Two solutions
differ by a unique element of $J$ mapping to the identity, hence by a
unique element of $H$. The frame theorem `orbitFrameTorsor` gives the
scheme torsor and its equivariant inclusion. In the other direction,
`Along.toQuotientUnit` uses the constant identity map for an $H$-torsor.

Now take smooth affine commutative groups on $X$ over a field $k$.
`ReductionAtlas.trivialReductions_eq_range` identifies classes admitting
such a map $a$ with the image on Picard components from $H$. For the
reverse inclusion one extends an $H$-torsor twice and compares the
composite with `Along.toQuotientUnit` by uniqueness of extension.
This equality needs no chart.

If $k$ is algebraically closed and a `ReductionAtlas X q` is given,
`ReductionAtlas.ker_eq_range` identifies this image with the kernel on
components. If moreover $X$ is locally of finite type, irreducible and
topologically noetherian, `ReductionAtlas.ker_eq_neutral_range` gives the
same kernel for the image from a `NeutralInclusion` into $H$. Indeed
`neutralReductionStatement` and `NeutralInclusion.surjective_finite_kernel`
give surjectivity from this subgroup on components.

This derives the two image comparisons in the right exactness argument of
Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6, underlying
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3.
It distinguishes the actual kernel from the neutral model of the generic
kernel. Verifying the quotient, the neutral inclusion and existence of the
lifting chart for specific models are separate geometric hypotheses.
