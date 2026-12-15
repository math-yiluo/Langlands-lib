# Geometry of one regular fibre and the Harris count

`RegularFibreClassificationStatement` asks for a bijection for each ordinary
Hecke label $g$ and each regular elliptic Frobenius class $i$. On the left
are the geometric fixed points at the source level for the transporter
$\operatorname{op}(g^{-1})$ whose regular index is $i$. On the right are
triples consisting of an ambient Hasse class, a class in the relative
Hasse kernel of the rational centralizer, and a supported level orbit for
the chosen representative of $i$. The assertion specifies existence of a
bijection, with no claim of canonicity. Its geometric content is stated
here as a hypothesis.

The setting is the Harris CM division case, with an unramified prime,
matching chart and hyperspecial level, sufficiently small tame level,
the specified reflex place and a positive Frobenius power. The auxiliary
test has regular support at a second prime and is nonzero on the entire
double coset of $g$. No coefficient system or normalization of the ambient
measures is needed in the classification statement.

This formulation isolates the parametrization in `regularTrace_of_fibreEquiv`
from the analytic and finiteness arguments. `regularCount_of_classification`
proves that it suffices for `HarrisKottwitzRegularPointCountStatement`.
Apply `regularCount_of_fibreEquiv` with the given finite Hecke combination.
`PointCountHeckeCoefficients.finite_fixedPoints` gives the required
finiteness for each label. For an active label,
`awayHeckeCombinationTest_ne_zero_on_coset` gives the nonvanishing
hypothesis for that same combination, so the assumed bijection applies.
This preserves both volume normalizations and the finite covolume in the
published formula.
