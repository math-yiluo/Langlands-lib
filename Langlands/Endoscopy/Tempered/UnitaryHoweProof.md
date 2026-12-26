# Shell descent for unitary characters

This module proves `UnitaryHoweStatement` as
`Langlands.Endoscopy.UnitaryRegular.unitaryHowe`, using a general
shell-descent lemma for matrix groups, `Langlands.Endoscopy.Tempered.matrixShell`.
The statement supplies the two local Fourier bounds of `LocalHoweStatement`
for the character expansion used in AGIKMS Appendix D.4, pp. 188–189.

## The shell lemma for matrix groups

`matrixShell` concerns a subgroup \(G\) of the units of \(M_\iota(E)\), where
\(E\) is a normed field that is a finite-dimensional extension of the local
field \(F\) with the module topology, and an \(F\)-subspace
\(Y\subset M_\iota(E)\) on which \(G\) acts by conjugation,
\((g\cdot x)=gxg^{-1}\). It assumes an exponential chart \(e\) from \(Y\) to
\(G\) with \(0\) in its source, \(e(0)=1\) and \(e(x)=\exp(x)\) as a matrix on
the source, and a compact open additive subgroup \(L\subset Y\) with the
following contraction property: for every \(p\in F^\times\) whose powers
tend to zero and every nilpotent \(x\in L\) there is \(g\in G\) with
\(p^{-1}(g\cdot x)\in L\) such that, for each \(s\in L\), some
\(u,y\in Y\) satisfy \(u-g^{-1}\cdot s\in L\) and \(u=yx-xy\).

Its conclusion: for every \(p\in F^\times\) whose powers tend to zero and
every sequence of distributions \(R\) on \(Y\), lattice invariance of \(R\)
and conic vanishing of \(R\) for \(p\) along the nilpotent cone
\(N=\{x\in Y: x \text{ nilpotent}\}\) imply `LocalHoweBounds N R`.

The proof runs as follows.

* `Generic.nilpotentFiber` writes \(N\) as a fiber of a continuous map,
  so \(N\) is closed.
* `shellDescent` is applied with \(L\) both as the compact open
  neighbourhood of zero and as the translation level. It needs the shell
  averages, which `tangentAverage` provides from the additivity of the
  action and a contraction on the shell.
* For a nilpotent \(x\) on the shell, the contraction property gives \(g\)
  and, for each \(s\in L\), the element \(u=[y,x]\) congruent to
  \(g^{-1}\cdot s\) modulo \(L\). `exponentialDirection`, applied to the
  inclusion \(Y\to M_\iota(E)\), the representation \(G\to M_\iota(E)\)
  and the chart \(e\), shows that \(u\) is a first-order orbit direction
  at \(x\). The matrix algebra is complete for the operator norm because
  it is finite-dimensional over the complete field \(F\).

## The unitary case

`unitaryHowe` first gives \(F\) its normed field structure and
\(E=F(\sqrt a)\) the normed field, normed algebra and ultrametric
structures of a finite extension; \(E\) then has the module topology and
is proper. Let \(\mathcal O\) be the closed unit ball of \(E\), the integer
ring of its valuation. It is open by ultrametricity and compact because
\(E\) is proper, so the matrices with entries in \(\mathcal O\) form a
compact open set. The inclusion of the Lie algebra into the matrices is a
closed embedding, so the preimage \(L\) of this set is a compact open
additive subgroup of \(Y\). The statement `UnitaryNilContractionStatement`,
through `unitaryNilContraction`, is exactly the contraction property of
`matrixShell` for this \(L\).

`matrixMixedChart` gives the mixed estimate of the chart and its
equivariance under conjugation on overlaps. `matrixHowe` takes the
invariant pairing, the character identity on chart tests and these chart
properties, derives conic vanishing for the dilations by \(t_k^2\), and
concludes the local Fourier bounds from a shell lemma of the form of
`matrixShell`. Supplying `matrixShell` with \(L\) and
`unitaryNilContraction` proves the statement.
