# Local archimedean factorization at finite level

`CoverArchimedeanLocalFactorizationStatement` says that a smooth finite-level function on a finite central covering is locally given by its smooth archimedean slice. For each covering point \(e\), there is a plot-smooth function \(h\) on the infinite adelic group with

\[
 \phi(ey)=h\big((\pi y)_\infty\big)
\]

for \(y\) near the identity in the covering.

The proof `IsArchimedeanSlice.eventually_apply_infinite` uses openness of the covering map to choose a small lift \(z\) of the infinite component of \(\pi y\). The element \(z^{-1}y\) lies over the finite adele subgroup. The neighborhoods can be chosen so this element belongs to the given finite level. Right invariance then reduces the value at \(ey\) to the value at \(ez\), where the archimedean slice applies. The converse germ restriction is `IsArchimedeanSlice.of_eventually_apply_infinite`.
