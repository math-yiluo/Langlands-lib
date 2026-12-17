# Covering weights with the tame outside condition

Fix a tensor realization `RealizesTensor`, central cutoffs, a nonzero
covering normalization $t$ and the Borel and Haar data in
`RealizedCoverWeightStatement`. Let $V$ be a finite set of finite places
with components $d_y$, write $A_y$ for `C.tracePlace (d y)` and fix positive
selected covering multipliers $b_y$. Assume every finite place outside $V$
is tame and that the global central character $\Omega$ is trivial on the
central part of each outside lifted level (`OutsideCentre`).

`realizedCoverWeight` gives a common $s\ne0$ with the following property.
For a finite right invariant quotient measure and any summand $X$ in
`tameTraceIndex` with central action $\Omega$, there are genuine local terms
$q_y$ giving isotypic models of $X$ with the restricted central characters.
For tensor factors with `TameOutside` away from $V$ and infinity, use
`selectedCover` of the pairs $x_y$ with scales $b_y$ at $V$. If $u$ is an
`ArchBlockValue` for these covering factors and $R$ satisfies the specified
`kpTraceTensorOperator` condition for the central cutoff average, then

$$
 \operatorname{kpDiscreteTraceWeight}(A,R,X)
 =s\left(\prod_{y\in V}A_y.\mathrm{cover}(q_y,x_y)\right)u.
$$

The terms are fixed as the tests vary. This formula assumes an archimedean
block value and leaves its evaluation separate.

The argument adapts `CorrectedPlaces.exists_weightFormula` to the tame index.
The outside central condition makes the constant homomorphism $1$ a level
correction. Its corrected embedding is the original one, so the fixed vector
of $X$ still works. The corrected units reduce to the scaled tame units.
`TensorAverages.exists_normalizedBlock` supplies an enlargement beyond which
those units have scale one. Use `realizedCoverBlock` for that enlargement.
At the remaining finite places `tameLevel_compact_open` gives compact open
levels, `CorrectedPlaces.outsideLine` supplies the invariant lines and
`CorrectedPlaces.Units.outside` gives the support and value conditions.
The realization identifies the descended character with $\Omega$ on the
centre. Thus `exists_blockScale` applies, and multiplying its nonzero
scalar by the one from the finite block gives $s$.
