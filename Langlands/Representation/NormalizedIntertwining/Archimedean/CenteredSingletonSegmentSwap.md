# Singleton swaps at the endpoints of centered segments

The surjections used in extremal-entry restoration for the Mœglin–Waldspurger I.8 (ii) quotient argument exchange one discrete series at a complex shift \(z\) with an intact centered segment at a shift \(w\). For a segment whose length is \(b+1\), the two real endpoints are \(\operatorname{Re}(w)-b/2\) and \(\operatorname{Re}(w)+b/2\).

`CenteredSingletonSegmentReverseSwapFor` restricts the coarse reverse-swap hypothesis to the two relevant ranges. In the upper range the desired product places the singleton second, and \(\operatorname{Re}(z)\) is at or above the upper endpoint with gap strictly less than one. In the lower range the desired product places the singleton first, and \(\operatorname{Re}(z)\) is at or below the lower endpoint with gap strictly less than one.

`centeredSingletonSegmentOrderedSwaps` derives the version for ordered two-block induction used by the crossed extensions, over either archimedean field. The discrete series itself is a singleton quotient by `isSegmentQuotient_self_zero`. The proof uses that quotient in the coarse reverse swap and identifies both sides with the ordered inducing data using `inducingData_heq_of_labels`. The upper swap moves the singleton to the right, and the lower swap moves it to the left.
