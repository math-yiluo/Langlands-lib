# Degrees from the regular level

Write \(B\) for the real trace form and \(X\) for the regular element.
The normalization in `ArchimedeanRootDirections` divides a root
\(\gamma\) by \(|\gamma(X)|\). For a classical weight \(\beta\) on
either side of the initial positive system, `ReadsRoots` gives
\(\gamma(H_y)=r\beta(y)\) on split central cocharacters, with \(r>0\).
Assume the Levi is standard and \(X=H_{\mathrm{level}}\).
Regularity then gives \(\beta(\mathrm{level})\ne 0\), so
`levelDegree` equals \(|\beta(\mathrm{level})|\). Its definition takes
the maximum with one to give a positive value even off the support.
`ReadsRoots.levelDegree_ray` cancels \(r\) to show that the degree times
the normalized ray on \(H_y\) is exactly \(\beta(y)\).

Fix any \(\delta\in\mathbb R^\times\). For the normalized ray
\(\alpha\), let \(D_\alpha\) be its trace dual. The evaluation scale
`RootSpectrum.traceScale` is \(\delta\alpha(D_\alpha)\) on nonzero
forms. Positivity of \(B\) on the split part makes this a unit.
With this scale `RootSpectrum.graded_dual` shows that the axis of
`RootSpectrum.graded` is trace dual to \(\delta\alpha\), including
the negative side obtained by reversing orientation.

`RootSpectrum.traceTwist` sends \(Y\) to the complexified form
\(\delta^{-1}B(Y,\cdot)\). By symmetry its evaluation on the axis
is \(\alpha(Y)\). Thus `ReadsRoots.levelDegree_axis` gives the argument
\(\beta(y)\) of the weight factor for the parameter `traceTwist` of
\(H_y\). This calculation is independent of the Weil blocks. It leaves
the comparison of the trace twist with a field's absolute value to a
choice of \(\delta\) in a concrete matrix model.
