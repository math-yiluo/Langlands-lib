# From the closed cone to integrability above two

`tempered_of_isNormalizedExponentTempered` assumes a unitary central character
and the normalized exponent condition. It proves analytic temperedness for
any Haar measure on the quotient by the full center.

Use Bruhat–Tits availability and the simultaneous standard basis to obtain
one special compact subgroup with both the Cartan and contraction properties,
as in `RationalSquareIntegrabilityReductionProof`. Choose a finite lattice
transversal. Each resulting chamber generator vanishes on all simple roots
except its own, so its uniformizer value lies in the center of the corresponding
maximal Levi. Use these same central points for the quotient-volume bound and
the coefficient estimate.

For $\varepsilon>0$ take $t=1+\varepsilon/2$. With $w$ the inverse Haar modulus
on a generator, `temperedLatticeCoefficientDecay` gives rates satisfying
$r^2w^{1/t}<1$. The finite compact-orbit lemma `compactTranslateLatticeBound`
extends the estimate uniformly over the compact translates and the finite
transversal, preserving these strict inequalities. The general Cartan cell
estimate `KazhdanPatterson.cartanLatticeMemLp` then yields integrability to
power $2t=2+\varepsilon$. The construction also works with an empty set of
simple roots.
