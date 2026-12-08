# Linear measurable realization of complex \(L^2\)

`exists_measurableLp_section` chooses a measurable representative of each complex \(L^2\) class by a linear map. The proof splits the surjective linear map from measurable square-integrable functions to their almost-everywhere classes.

`squareIntegral_le_of_measure_le_smul` gives a finite square integral and a bound by \(\sqrt C\) times the original \(L^2\) norm when the new measure is bounded by \(C\) times the original one. The proof applies the measure comparison for `eLpNorm` and expresses that seminorm in terms of the square integral. Both lemmas give the measure-theoretic steps used in the weighted Hilbert realizations for the adelic group and its finite central coverings.
