# The nilpotent stabilizer modulus for split symplectic and odd orthogonal groups

`SplitNilpotentStatement` specializes `MatrixModulusStatement` to the
`SplitBC` models for AGIKMS (arXiv:2410.13504v3, Appendix A.3 and the
scaling argument of Appendix D.3, pp. 183–184). Work over a nonarchimedean
local field of characteristic zero. Take $G=\operatorname{Sp}_{2n}$ or
$\operatorname{SO}_{2n+1}$ in the pinned matrix model with its locally
compact second countable topology and Borel measurable structure, and
$V$ its Lie algebra with `SplitBC.adjointAction`.

For any nilpotent $x\in V$, the condition `OrbitModulus` holds with
exponent $\operatorname{rank}(y\mapsto xy-yx)$ for $y\in V$. This
provides the stabilizer calculation used by `OrbitScalingStatement`
for lower orbits as well as regular ones. The index is given by a rank
and no classification of those orbits is assumed.
