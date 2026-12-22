# Oriented splitting factors for regular lifts

`UpperRootPresentation` packages the geometric inputs over a characteristic
zero field \(F\) with separable closure \(K\), an embedding
\(\tau:F[\omega]\to K\) and a scale \(t\in F^\times\). These are a rational
splitting on the derived cover, a conjugation identifying the pinned torus
with the preimage of the elliptic torus in the ordered eigenbasis, and
the simple root and root maps of `HasUpperRootMaps`. The results are
conditional on such a presentation.

Transport the simple root through the conjugation and the projection of
the preimage torus. The resulting `orientation` is nonzero because both
maps induce equivalences on character lattices. For every rational scale
\(s\), `presentation` combines the two laws of `orientedADatum` with
`isSplittingPresentation_of_rootMaps`. For \(s\) the imaginary coordinate
of a representative \(x\) of a regular lift, `orientedADatum_lift` identifies
the value at the orientation character with \(\tau(x-\bar x)\).

## Factor comparison

Now let \(F\) be nonarchimedean local and use a continuous homomorphism
from a topological group into the absolute Galois group with dense image.
For a lift \(p\) and a matching element \(\delta\), `lift_factors` gives
the explicit value \(v=\texttt{splittingValue}(\tau,st)\) of
\(\Delta_I\) and a unique value \(w\) satisfying the relative factor
condition and
\[
  vw=\operatorname{pinnedRoot}(t,p,\delta).
\]
The proof evaluates the splitting value by its norm boundary, uses
`isDeltaIIIOneValue_iff_classSign` for \(w\) and compares the product
with `pinnedRoot_representative`. For two representatives of the same
lift, uniqueness of the relative value gives a common unit \(w\).
Cancelling it proves `splittingValue_independent` for these data.

Under the auxiliary character hypotheses `IsChi` and
\(\operatorname{rootParameter}_\chi(y)\theta(\operatorname{hilbertMap}(y))=1\),
`lift_classical` identifies `pinnedClassical` for every rational auxiliary
scale with \(vw\) times `liftSign` of \(p\), using `pinnedRoot_comparison`.
This specializes the splitting and relative factors of Langlands and
Shelstad, *On the definition of transfer factors*, §§2.1–2.3, 3.2 and 3.4,
in the conventions of `SplittingValue` and `CoverFactor`.
