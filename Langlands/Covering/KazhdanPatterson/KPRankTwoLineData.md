# A common basis for the relative spectral line and scattering

`LineBasis` strengthens the data of `ScatteringBasis` by retaining `EisensteinLineExpansion` for the same family. The basis of the inducing Hilbert space is countable. Its inducing functions represent the basis vectors in the specified Levi chart. For every left-finite test, right convolution of each corresponding Eisenstein series agrees on the imaginary axis with a family having a standard scattering expansion. The line expansion also provides the continuity and invariance hypotheses used by `EisensteinLineExpansion.truncation` for smooth adelic tests. These are separate conditions on tests.

`RankOneLineData` pairs this basis with `CompactPairings`. The maximal compact, Levi charts, projections and relative parameter chart are shared. Evaluation on the chosen coroot recovers the real coordinate. The Maass–Selberg estimates are on compact parameter intervals and allow every `CentreChart`.

`rankOneLineData` constructs these data for a minimal standard index with one simple relative root. As in `rankOneCutoffData`, choose the compact from the truncation estimate and take the coroot coordinate and mixed expansion from `cutoffAtCoroot`. Keep the continuation witnesses of that expansion. They give `StandardExpansion` after left-finite convolution by `exists_convolvedFamily` and `standardScattering`, and give `EisensteinLineExpansion` by `eisensteinLineExpansion`. Extend the inducing chart to all standard indices and apply `TruncationEstimate.diagonal` with this extension.

`exists_borelLineData` specializes the construction to the upper triangular Borel of $\mathrm{GL}_2$ over a number field using its unique simple root, the standard representation, and `exists_centreChart`.
