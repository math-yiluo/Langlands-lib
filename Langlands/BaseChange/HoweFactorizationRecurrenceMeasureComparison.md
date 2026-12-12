# Comparison of centralizer measures in two Howe descents

Let \(x\) be a regular semisimple multiplication matrix over \(M\), let
\(\rho(x)\) be its lower restriction matrix, and let \(\phi(x)\) be its
image under a continuous group isomorphism to a general linear group
over \(Q\). Suppose the maps from the two lower groups to a common
measurable space agree on the images of every multiplication matrix
under \(\rho\) and \(\phi\). The map from the restriction group is a
measurable embedding.

`howeFactorizationRecurrenceMeasureComparison` assumes that the two
centralizer measures have equal pushforwards to the common space. It
proves that the measure on the centralizer of \(\rho(x)\), pushed into
its ambient group, equals the measure on the centralizer of \(\phi(x)\)
transported back through \(\phi\) and pushed through \(\rho\).

Every matrix in the centralizer of \(x\) represents multiplication by a
field unit, so the two compositions agree on that centralizer.
Functoriality of the measure pushforward and injectivity of pushforward
by the measurable embedding give the result. This transports the
common-centralizer condition used when comparing the two descents in
[Waldspurger (1991), *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*, VIII.1(i)](https://doi.org/10.4153/CJM-1991-049-5).
