# The even orthogonal section from the full projected trace

Let $T$ be `sumWeilTrace x` and let $a$ be the image of $-1$ in the
complex subgroup of the real Weil group. `MatchesOrthogonal x φ` requires
an admissible standard image of the even orthogonal section $\phi$ with
character

$$
 w\longmapsto \frac{T(w)+T(aw)}{2}.
$$

This test uses both components of the Weil group. It depends only on the
sum and the section. The normalization comes from `AngularFactors.project`
in `ProductRealWeilTrace`.

`IsOrthogonalImage.admissible` transports admissibility from a matrix
realization. Its dimension agrees with the standard degree. Composing the
inverse of `orthogonalBasis` coordinates with the given realization gives
a simultaneous change of basis, to which `parameterConjugation` applies.
`IsOrthogonalImage.iff_trace` now compares a realization of arbitrary size
with the standard one. In the reverse direction the trace at the identity
gives equality of dimensions, then the character rigidity comparison
`weilTrace_iff` identifies the two classes.

For any angular factors with the orthogonal factor of degree `s.NO`,
`AngularFactors.matches_iff` identifies the projected test with realization
of that factor by the section. Even before identifying the degree, the
correcting character in the projection takes value one at the identity.
Consequently the equality there forces `s.NO` to equal $2(m+1)$. The
correcting character raised to the parity of this degree is trivial
everywhere. For discrete data `Discrete.angularFactors` supplies the factors,
so `MatchesOrthogonal.degree` needs no choice of representatives.

For a torus cocycle composed with any elliptic lift, `composed_image` gives
a realization on its standard lift. The projected test is therefore equivalent
to equality of standard classes, which `lift_class_iff` characterizes by a
cohomologous weight cocycle with the given signed spectrum. For degree
$2(m+1)$ and discriminant character taking value $(-1)^{m+1}$ at $j$,
`realTorusLift` supplies one injective outer-equivariant lift that works for
every signed placement. Applying it to the ordered chamber produces a
matching section. This construction uses no stability or finiteness of the
dual centralizer as input.
