# Stable orbital rows in an exponential chart

`Langlands.Endoscopy.Tempered.StableFiberStatement` is a derived
criterion for `ChartRows.Fiber` on the stable side of the local transfer
used with the character expansion in AGIKMS, Appendix D.4, pp. 188–189.

Let \(G\) be connected reductive, affine and locally of finite type
over a nonarchimedean local field \(F\) of characteristic zero. Fix a
convergent Lie kernel with compact-normalized centralizer measures,
an open partial homeomorphism \(e\) satisfying `IsLieExponential`
on its source, and \(X\) in that source.

* In a family of regular Lie orbital rows, the chosen row represents
  exactly the rational orbits of the geometric class of \(X\) over
  \(F^{\mathrm{sep}}\), with coefficient one on each orbit.
* In the group transfer datum with identity twisting, the chosen row
  represents exactly the rational orbits of the geometric class of
  \(e(X)\), without repetition. Every such orbit meets the chart target.
* Each group representative has centralizer measure of mass one on the
  largest compact open subgroup and factor
  \(\lvert D_{\mathfrak g}(X)\rvert_F^{1/2}\), where the absolute value
  is residue normalized.

Then the group row and the Lie row constructed by `KernelRows.rows`
form a fiber for \(e\). In particular every Lie orbit in the row meets
the chart source, the Lie terms use compact-normalized measures, and
the two unions of orbits agree with their weights in the chart. The
formula for the group factors is a hypothesis here.
