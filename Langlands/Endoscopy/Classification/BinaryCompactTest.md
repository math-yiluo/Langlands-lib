# A compact test on the entire general linear group

For a compact open set $P\subset E^\times$, `matrixTestSet` takes the integral two-by-two matrices with unit trace and
$$
 \frac{\det A}{(\operatorname{tr} A)^2}\in P.
$$
This is an elementary way to prescribe the triangular values in `BinaryOrbitGeometry` while defining the test on the full matrix group. The trace condition cuts out a clopen set on which the displayed ratio is continuous. Its preimage condition is clopen there, so intersecting with the integral matrix box gives a compact open set. All its determinants are nonzero. Mapping each such matrix to the pair of that matrix and its inverse shows compactness also in the topology of the general linear group.

Integral conjugation preserves integrality by the subring property, and it preserves trace and determinant. Multiplication by a unit preserves integrality and the unit trace condition, and the two powers in the ratio cancel. The formula for the pinned twist then yields twisted invariance under the integral subgroup as well.

`SmallShell P t` requires valuation $v(t)<1$ throughout the set and stability of membership under multiplication by $u$ with $v(u-1)\le v(t)$. For a triangular matrix with diagonal $a,b$, integrality and unit trace require at least one of these entries to be a unit. If $b$ is a unit then on the test $v(a)=v(t)$. Multiplication by $(a+b)/b$ twice converts the displayed ratio to $a/b$ without changing membership. Conversely $a/b\in P$ forces $v(a)=v(t)$ and the trace to be a unit, so the same argument applies in reverse. Exchanging the diagonal entries covers the other case. `SmallShell.exists_test` uses a scalar multiple of the indicator, giving the triangular formula and both invariances for the same Schwartz–Bruhat function.
