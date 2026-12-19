# Finding one residue class for the two fields

The synchronization in [ProductGlobalization](ProductGlobalization.md)
uses a common scale for two prescriptions, as in AGIKMS, arXiv:2410.13504v3,
Appendix E.3, pp. 197–199. Here the common-scale condition is reduced to
an arithmetic progression by [periodicity of the central tests](ProductCentralTests.md).
The argument is a consequence of the stated central tests and the integral
scaling convention in these modules.

## Fixed finite characters

`P.Occurs n` means that a real discrete sum with marked weights $n\mu$
exists in the supplied image and has the specified auxiliary central
character. Such $n$ is odd by the presence of a symplectic plane. For
$n>2B$, where $B$ is the gap bound of the problem, `scaled_separated`
proves all the strict inequalities for the scaled list. Indeed an integral
weight or difference which is positive is at least one, so its multiple
is at least $n$.

Write $M_T,M_U$ for the products of the test group orders in the two
fields, and $p=2M_TM_U$ for `jointPeriod`. Then `commonScales_iff` proves
that `CommonScales` is equivalent to the existence of one $0\le r<p$
with the following properties.

* Both families of central tests are balanced at $r$.
* `P.Occurs n` holds for arbitrarily large $n$ with $n\bmod p=r$.

The proof first uses `balanced_period` and Euclidean division to reduce
both tests modulo $p$. Given common scales, apply `Filter.frequently_exists`
to the finitely many possible residues at arbitrarily large scales. One
residue occurs for arbitrarily large admissible scales. Any one of those
scales certifies balance at the residue. Conversely take a real occurrence
in that residue beyond both the required cutoff and $2B$. Balance,
positivity and separation then hold simultaneously.

## When the restrictions on the diagonal subgroups may be chosen

`corrected_common` shows directly that fixing both corrections at scale one
works if there are real occurrences at $1+pq$ for arbitrarily large $q$.
More generally `exists_corrections_iff` shows that arbitrarily large real
occurrences alone are equivalent to the existence of a single residue
whose two corrections give `CommonScales`. Again choose a residue attained
arbitrarily far out. Correcting both characters there preserves the test
groups and hence the period. Balance at that residue follows directly
from the definition of the correction.

For two totally real fields of consecutive degrees, `synchronize_corrected`
chooses these restrictions first. It proves common scales and combines
[identification](ProductRealModel.md) with the supplied synchronization
implication to deduce synchronization **if both single-field prescriptions
with these fixed restrictions hold**. The existence of the required real
occurrences is an input. Constructing automorphic lifts that realize the
finite restrictions and satisfy the finite image and sparsity conditions
remains a separate global problem.
