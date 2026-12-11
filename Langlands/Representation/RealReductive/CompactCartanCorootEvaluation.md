# Coroot evaluation and reflection on a compact Cartan

`compactCartanCorootEvaluation α` rescales the trace pairing with the root \(\alpha\) so that \(\alpha\) evaluates to \(2\). Its value on any form is the real part of that form evaluated on the complex coroot `normalizedCartanCoroot`. On a root, this value is integral by the finite-dimensional adjoint action of the coroot \(\mathfrak{sl}_2\) triple.

`compactCartanReflectWeight α` takes a form \(\beta\) to \(\beta-\beta(\alpha^\vee)\alpha\). For a compact root \(\alpha\), this agrees on roots with transport by the compact root-plane exponential. The adjoint action transports root spaces and commutes with the Cartan involution, so the reflection preserves both the roots and the compact roots. These properties give the coroot evaluations used in comparing the full and compact half sums of positive roots.
