# The reduced lattice quotient in dimension zero

`SpringerZeroQuotientStatement` treats a split pinned group over a finite
field $k$ in `GoodCharacteristic` and an algebraic closure $K$ of $k$. Fix
a `SpringerComparison` and a disc parameter $a$. Use a presentation $P$ of
the local Picard functor by finite type stages and a presentation $M$ of
the affine Springer fibre by projective stages. Assume either that $a$ is
generically regular semisimple and $M$ has dimension zero, or that the root
discriminant of $a$ is a power series unit.

Let $\Lambda$ be a finitely generated torsion-free commutative group with
a lift to the geometric Picard points identifying it with the maximal free
quotient of the component group, as specified by `IsComponentLift` for
$P$. Explicitly, the lift splits a group homomorphism to $\Lambda$ whose
fibres identify points when some common positive power puts them in the
same connected component.

The Springer presentation admits a scheme reduction. Each such
reduction is étale over $K$ and has a projective lattice quotient in the
sense of `HasProjectiveLatticeQuotient`. For every compatible reduced
lattice action, the fppf quotient is represented by a reduced projective
scheme finite étale over $K$. The quotient map is surjective and étale and
has a section which is both an open and a closed immersion.

This is the dimension-zero case of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 3.4.1 (p. 43), with additional conclusions
from discreteness. Compare Corollary 3.7.2 and Proposition 3.7.5 (p. 47).
The unit-discriminant alternative comes from `SpringerGoodReductionStatement`
using the regular orbit of Lemma 3.3.1 (p. 42). In dimension zero, the
reduced scheme is discrete, so freeness on geometric points suffices for
`SpringerComponentQuotientStatement`. The section need not be canonical.
