# Haar volume in an ultrametric chart

`Langlands.Endoscopy.Generic.ChartVolumeStatement` gives a sufficient
condition for `LocalHaarChart`. Its intended use is to compare the Haar
characters on a group and a stabilizer in `RadicalModulusStatement`, in
the homogeneity argument of AGIKMS, Appendix D.3, p. 184. The chart
criterion is an internal result.

Suppose $V$ is a proper ultrametric normed space over a nontrivially
normed field and $G$ is a second countable Hausdorff topological group.
Let $e$ be a homeomorphism between open subsets, defined at zero with
$e(0)=1$. Suppose the error in the group law
\[
 (x,y)\longmapsto e^{-1}(e(x)e(y))-(x+y)
\]
has strict derivative zero at $(0,0)$. Then one can normalize additive
Haar measure on $V$ and left Haar measure on $G$ so that every compact
subset of some neighborhood of zero has compact image of the same
volume. The statement concerns the existence of compatible normalizations.
It does not specify the constant for an independently chosen pair of
measures.
