# Smooth inputs for the complex place comparison

For a complex place $v$ of a number field $K$, `complexEvaluation` evaluates
an infinite adele at $v$ and identifies the completion with $\mathbb C$.
Continuity follows from continuity of evaluation and the isometry of the
identification. By `mem_smoothFunctions_of_contDiff_map`, pulling a smooth
matrix extension back along this map gives a smooth function on
$\mathrm{GL}_r(K_\infty)$.

For a compactly supported function with a smooth extension $F$ to complex
matrices, `coverTest_input` proves the local conditions `kpTraceInputAt`.
Write $P$ for `project` and $\chi$ for `phase`. Around each cover element $g$,
the test on $gy$ is given by the smooth function of $P(y)$

$$X \longmapsto \chi(g) F(P(g)X).$$

Indeed $\chi(y)=1$ in a neighbourhood of the identity. The previous
pullback supplies the required smooth slice. Continuity, compact support and
the transformation under the kernel follow from `KPArchComplexCoordinates`.

`linearPower_input` gives continuity, compact support and smoothness after
infinite adelic evaluation for every linear power of `KPArchComplexPowerMatch`.
`coverPower_input` gives the local input conditions for every corresponding
cover power. Both use the extension theorem of `KPArchSmoothPowers`, absorbing
the constant dilation factor into the cover-side extension.
