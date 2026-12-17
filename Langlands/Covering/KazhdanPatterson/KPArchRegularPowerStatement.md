# Regular power pullbacks at infinity

Let $K$ be a number field, $G=\mathrm{GL}_r(K\otimes_\mathbb Q\mathbb R)$,
and $n>0$. In `KPArchRegularPowerStatement`, $C$ is a compact subset of
$G$ whose elements are regular semisimple in every infinite completion.
Then $D=\{x\in G:x^n\in C\}$ is compact. If a complex function $f$ on $G$
vanishes outside $D$ and coincides near each point of $D$ with a smooth
function on $G$, it defines a `SmoothCompactKernel K r` with exactly those
values. Smoothness here uses the mixed real coordinates of `ArchimedeanGL`.

This is the archimedean counterpart of the support argument in
`KPRegularPowerCompactness`. The same normalization of matrix entries
works with compact closed balls in each completion. The isomorphism
`KPArchRadial.infiniteCoordinates` then gives a compact bound at all places
simultaneously. The local formulation for $f$ is motivated by corrected
power pullbacks of covering tests. Their formulas need only be smooth near
roots of the projected support. No assertion is made about compactness
when that support contains singular matrices.
