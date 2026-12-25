# Proof of the selection of descent classes by localization

`Langlands.Stabilization.Descent.descentSelection` proves
`DescentSelectionStatement`. The source is Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.3,
p. 875 and VII.7.5(1)–(4), (6)–(12), pp. 878–881. The proof uses
`descentDoubleClasses` from the module
`Langlands.Stabilization.Descent.DescentDoubleClassesProof`, both for
the global inclusion and for each local inclusion.

## Localization of the boundary

For a global representative $y$, apply the local inclusion to the
restriction of $z_y(\rho_v(\sigma))$ on coefficients. By the
commutative square of inclusions, the result is

$$
g_v(y\,\rho_v(\sigma)(y)^{-1})
=g_v(y)\,\sigma(g_v(y))^{-1}.
$$

Injectivity of the local inclusion proves the cocycle equality used
in `Localization.on_boundary`. For arbitrary cohomology classes,
`Localization.on_class` takes a locally constant representative and
applies the same square to each value.

## Local double classes and the image of $S$

By `descentDoubleClasses` locally, meeting the double class of an
element of $K_v$ is equivalent to equality of the two local invariants
(`Localization.meets_iff`). All such invariants become trivial in the
local ambient group. The two compatibilities above therefore show that
the selected representatives are exactly the inverse image of $T$ and
that every member of $T$ maps to the neutral class locally in the
ambient group. Intersecting $T$ with the global image from
`descentDoubleClasses` gives the image of $S$.

## The abelianized comparison

For $v\in V$, the only element of $K_v$ is the identity, whose
invariant is the neutral class (`base_neutral`). Off $V$, applying
$\beta_v$ gives membership in $P_v$ by the assumed image formula.
Conversely, choose a preimage in $K_v$ using that formula and use
injectivity of $\beta_v$ to get equality of the unabelianized classes.
This proves $T=C$.

On $C$ the global ambient comparison applies because all local ambient
images are trivial. Together with preservation of the neutral point,
it gives (12). Substitution gives the image $U$, and the restriction
clause of `descentDoubleClasses` gives the claimed bijection.
