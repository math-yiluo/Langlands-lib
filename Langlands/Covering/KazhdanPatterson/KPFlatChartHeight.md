# Smooth parameter-dependent Borel heights on fixed finite slices

Fix a finite adelic component and a subset `s` of a real normed space. `BorelIwasawaHeightFixedFiniteSmoothnessStatement` assumes a real \(C^\infty\) complex exponent map on `s` and a \(C^\infty\) map on `s` into `ArchimedeanGL` with its real matrix manifold structure. The Borel Iwasawa height formed from these maps and the fixed finite component is real \(C^\infty\) on `s`.

The result follows from `contMDiff_log_iwasawaNorm_slice` and the defining exponential formula for `borelIwasawaHeightCharacter`. The proof composes the smooth vector of real logarithmic Iwasawa norms with the varying archimedean component. It includes each logarithm in `ℂ`, multiplies it by the corresponding exponent coordinate, sums over the diagonal, and applies the complex exponential.
