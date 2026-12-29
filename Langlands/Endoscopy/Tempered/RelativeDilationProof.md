# Independent square dilations of relative transfer values

[`RelativeDilationStatement`](RelativeDilationStatement.md) has two parts.
The first concerns the set of possible relative values, and the second
concerns the absolute kernel chosen in `OrdinaryData`. The proof of
`relativeDilation` uses uniqueness only in passing from the first to the
second.

## Transport of a relative value

Write \(p=(y,x)\), \(q=(y',x')\), and let \(a,b\in F^\times\). A witness to
`KernelRows.RelativeAt C y x y' x' v` includes a diagram for each pair
and choices realizing the [relative value](../LieTrace/OrdinaryGeometry.md)
\[
  v=\frac{I(p)}{I(q)}\,III(p,q).
\]
The discriminant weights belong to the orbital integrals and do not enter
this formula.

Apply [`scaleDiagram`](DiagramDilationProof.md) to the first diagram with
scalar \(a\). It keeps the torus embeddings and the lift to the simply
connected cover, and multiplies the toral Lie coordinates by \(a^2\).
In `KernelRows.scaleFactor` the new \(a\)-data are
\[
  A^{\mathrm{new}}_\alpha=\iota(a)^2 A_\alpha,
  \qquad \iota:F\longrightarrow K.
\]
By `rootValue_dilate` these still agree with the root differentials.
The same dual element satisfies the transport condition, and
[`squareSplitting`](SquareSplittingProof.md) preserves its splitting
value. Apply the same construction to the second diagram with scalar
\(b\).

`KernelRows.relativeAt_dilate` reuses the quotient torus, its two maps,
the cocycle and its local constancy proof, the fixed dual element and the
pairing witness. The cocycle equations involve the unchanged lifts and
inner twist cochain. Thus \(III\) and both splitting values stay fixed.
This transports \(v\) to \((a^2p,b^2q)\). Applying the construction to
that pair with \(a^{-1},b^{-1}\) proves the converse. The equivalence
requires neither a matching assumption nor `C.CarriesRoots`.

## Homogeneity of the ordinary kernel

Under `OrdinaryGeometry C D`, `diagramDilation` gives stability of the
rows and the matching locus. Off this locus both kernel values vanish
by the support condition. On it, write \(\Delta(p)=D.\Delta(y,x)\).
Since \(\Delta(p)\ne 0\), the geometric ratio condition realizes
\(\Delta(p)/\Delta(p)=1\) as a relative value at \((p,p)\). Taking
\(b=1\) in the transport gives a relative value of \(1\) at \((a^2p,p)\).

Apply the geometric ratio condition again, now at \((a^2p,p)\). It gives
possibly different diagrams realizing \(\Delta(a^2p)/\Delta(p)\).
Connected reductivity of \(G,S,H\) and the root and coroot compatibility
`C.CarriesRoots` allow the assumed
[`RelativeValueUniqueStatement`](../LieKernel/RelativeValueUnique.md)
to identify these two values. Hence the ratio is one, which is precisely
the remaining condition for `KernelRows.Homogeneous D` in `diagramDilation`.
