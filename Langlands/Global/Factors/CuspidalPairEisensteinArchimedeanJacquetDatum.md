# Compact Levi data for the adelic lift

`compactLevi` is the product of the standard maximal compact subgroups of the two archimedean Levi blocks. Its compactness follows from compactness in each block. `compactLeviHaar` is its Haar probability measure, and `compactLeviEmbedding` is the continuous block-diagonal inclusion into the archimedean general linear group.

For an archimedean function \(a\) and an adelic Levi function \(w\), `compactDatum` takes the average of \(a(\kappa k_\infty)w(m(\kappa^{-1},1))\) over the compact Levi. `IsFiniteCompactDatum` requires that \(a\) lie in a finite-dimensional space of smooth functions stable under right archimedean compact translation. The module derives continuity from this smoothness.

This average is a construction of the Library for lifting archimedean compact data to an adelic section, using the normalized compact slice of `AdelicBlockScalarSections`. The lift takes the place of the factorization into local Whittaker functions in Shahidi, *On certain L-functions* (1981), proof of Theorem 5.1, pp. 351–352 (PDF pp. 56–57), where the archimedean local factors are studied. Averaging pairs the translation of the compact argument with inverse translation of the Levi argument, which supplies the compact covariance used in the lift.
