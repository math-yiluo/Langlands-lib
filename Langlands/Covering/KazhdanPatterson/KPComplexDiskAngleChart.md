# Angular coordinates for the complex rank-one disk

`KPComplexDiskAngleChartStatement` expresses the determinant-one disk matrix in
smooth angular coordinates. For angles \((\phi,\theta)\), its off-diagonal
entries are \(-y\) and \(\overline y\), where \(y=\sin(\phi)e^{i\theta}\).
The diagonal entries are \(\cos(\phi)\). For \(t\in[-1,1]\), substitution of
\(\phi=\arcsin(t)\) recovers `complexDiskCompact` at \(te^{i\theta}\).

The coordinate comes from the disk matrix in the complex rank-one Iwasawa
decomposition. The determinant is one by the trigonometric identity for
sine and cosine. Entrywise smoothness and the open embedding of the
invertible matrices give smoothness into the general linear group, including
at \(\phi=\pi/2\).
