# Separating a single orbital coefficient

Arthur, *A stable trace formula I. General expansions*, §7, p. 93, introduces
the discrete sets $\Gamma^{\mathcal E}$ and $\Delta^{\mathcal E}$. In the
proof of Proposition 10.3, §10, p. 138, he passes between coefficient
identities and identities on tests with bounded support. The implication
from tests to individual coefficients uses the ability to isolate a fixed
index before increasing $S$.

`GeometricTests.DiscreteIndices` is an explicit finiteness hypothesis for
that implication. For every set contained in a finite union of test
supports, only finitely many indices in $E$ lie over semisimple parts whose
loci meet that set. This counts indices even within one part. The condition
is imposed on $E$, which can be much smaller than the full basis.

`OrbitalSeparationStatement` gives a test evaluating to one at the chosen
index and zero at all other indices of $E$. It assumes orbital local
variation as defined in `GeometricLocalization`, including its uniform
support bound. Either the invariant basis or the extended endoscopic basis
can be used, with no dimension bound on a whole part. The statement is an
algebraic consequence of the hypotheses. It neither establishes discreteness
of the global index sets nor constructs local variation on the groups.
