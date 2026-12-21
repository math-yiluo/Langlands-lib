# Proof of specialization on the mixed family

`mixedSpecialization` proves `MixedSpecializationStatement`, a criterion derived from Steps 1–4 of AGIKMS, Theorem 6.5.1 (pp. 114–117 of arXiv:2410.13504v3).

For an open subgroup \(V\), the chart from \(t\) to \(s\) embeds the \(V\)-fixed vectors at \(t\) into the \(K\cap V\)-fixed vectors at \(s\). This follows from equivariance under the compact open subgroup \(K\). `Series.admissible` uses finite dimensionality of the latter space and smoothness of the induced representation. Applying this to the three intermediate induced spaces and to the target of the left long operator transfers admissibility from the origin in the full parameter space to the marked exponent. The image is admissible by its injective inclusion.

The four products on the generic imaginary locus give the upper rectangle on the punctured exponent line by `upper_of_four`. The same rational presentations and regularity of the maximal operator give regular arrows. `diagramRegularity` now applies with the admissibility just proved.

`integralLine` constructs the integral comparison data from the two separate realizations, using the bottom denominator from the mixed family. `rawContinuation` gives the raw comparison on a punctured neighborhood of zero. The lift it uses for the fine Levi and the maximal lift have the same representative. Consequently `traceGamma` supplies the common factor, the two nonvanishing mixed factors and the identification of their quotient with `X.ratio`.

If \(V(Tf)\ne0\), the section \(Tf\) tests \(V\) and \(f\) tests \(VT\). With these two tests, naturality and injectivity, `specialization` gives commutativity with the extended quotient and the inverse correction on the included image. The proof uses the mixed rational and integral hypotheses stated in the criterion.
