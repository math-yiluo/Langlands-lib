# Local representatives of the defect

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.4.4, pp. 974–977, construct the local map by first representing the
geometric defect near each semisimple stable class. `EpsilonGermStatement`
gives the local calculation and the subsequent extension from regular
support to the class. `A` and `B` are the compact orbital test spaces of the
bottom Levi and the ambient space, respectively, with Haar coordinates fixed.

## Exceptional classes

For a set `X` of ambient semisimple parameters, `tests00 B q X` is the
intersection of the kernels of projection to the local test quotients at
those parameters. `ExceptionalStatement` identifies membership with
annihilation by all geometric distributions supported on each specified
class. This is the orbital condition of p. 975 in the local quotient model
of `Endoscopy.Weighted.OrbitalGerm`. For the particular triples of III.6.2,
`X` is to consist of the stable classes meeting the set of elements whose
adjoint action preserves a pinned Borel pair defined over the field.
Otherwise `X` is empty and the subspace is the entire compact quotient.
The class parameters and exceptional set are inputs to this statement.

## Weighted germs

`GermData` is for the proper Levi case. The bottom class is `y`, its ambient
class is `ambient`, and `E` is the equisingular locus in the bottom parameter
space. The filter `equisingularNear` restricts proximity to distributions
supported over `E`. The ordinary and endoscopic `WeightedExpansion` hypotheses
are the expansions of II.2.3 and II.2.6 in these coordinates. The proper
terms separate the bottom Shalika projection from the strictly intermediate
Levis. On those Levis, agreement of the weighted forms on the germ ranges
and eventual equality of the germ representatives are the induction inputs
from II.1.16(i) and II.2.7. Outside `X` the ambient germ comparison is the
input from III.8.5. At exceptional classes only the support of that term is
required. The ordinary germ and lifting results of II.2.1–2 are used through
`Weighted.OrdinaryShalikaLaws`.

## Conclusions

`InterpolationStatement` realizes any linear family of functionals on the
local geometric dual by a linear choice of compact test classes, assuming
the local test quotient is finite-dimensional. For $D=I^{G,\mathcal E}_M-I^G_M$
and ordinary Shalika projection $g$, `LocalDefectStatement` gives a linear
choice $\varphi$ such that near the class, for each allowed $f$,
\[
 D(\gamma,f)=D(g\gamma,f)=\gamma(\varphi(f)).
\]
These are VIII.4.4(3) and (2). The neighborhood may depend on $f$. The final
implication is the lifting step on p. 977. An evaluation functional satisfying
the ordinary Shalika property and agreeing with the defect on the span of a
detecting regular locus in `E` also agrees on every distribution supported
at the class. Gluing local solutions and proving that a global almost compact
evaluation has the required Shalika property are separate issues.
