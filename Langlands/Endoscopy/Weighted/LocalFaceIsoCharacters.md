# Testing face heights on rational characters

For the ordinary local factors of Halleck-Dubé, Lemma 16.14,
equation (16.2.2), p. 154, this gives a criterion for the height
comparison under an integral face identification. It follows from
functoriality of character valuation and the radical calculation in
`LocalFaceIsoRadicals`.

Suppose the face identification preserves the base Levi. For each
rational character of that Levi, restrict it to the chosen torus in
the ambient coordinates. Alternatively, first pull the character back
along the induced base Levi isomorphism and restrict it in the smaller
coordinates. `PreservesLevi.Characters` asks that every vector of the
smaller fixed flat give the same evaluation in the two coordinate
systems.

Assume also that the smaller fixed flat is contained in the ambient
base Levi fixed flat. `PreservesLevi.base` compares the two lifts of
the negative valuation heights by applying the injective character
evaluation map of the ambient base Levi. The evaluation of the smaller
lift is the negative valuation height of the pulled-back character,
which equals the ambient evaluation by functoriality. The inclusions
commute by the defining equation of the base Levi isomorphism.
`PreservesLevi.heights` now uses `PreservesLevi.radicals` and the
single-factorization comparison to identify the two height ranges.
