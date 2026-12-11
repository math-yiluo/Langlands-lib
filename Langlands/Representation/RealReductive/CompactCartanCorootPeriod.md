# The real coroot direction and analytic integrality

`compactCartanCorootGenerator α` is the real Cartan vector whose complexification is \(i\) times the normalized complex coroot of \(\alpha\). The imaginary part of a form on this vector is its normalized coroot evaluation.

On a compact Cartan of an inner-type group, the normalized complex coroot is the diagonal member of the root \(\mathfrak{sl}_2\) triple. The ambient left multiplication representation gives it period \(2\pi i\) by `complexExp_sl2_period_of_cartan`. Its corresponding real vector therefore exponentiates to the identity after scaling by \(2\pi\), since the real group embeds in the complexified ambient units. If a form is the differential of a Cartan character, its exponential at the period is one. Applying the scalar exponential kernel calculation gives the integer evaluation in `exists_int_compactCartanCorootEvaluation_of_isAnalyticallyIntegral`.
