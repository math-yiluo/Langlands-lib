# Discrete series and limit characters in split rank at most one

`discreteSeriesCartanCharacterRankOne` assembles the five conclusions of the
elliptic Cartan character formula under `HasSplitRankAtMostOne`.

The semisimple parametrization and compact central product give discrete
series models for the Weyl expansion. The expansion argument transports the
character to the chosen Cartan and also handles limits. The two rank-one
numerator formulas give the prescribed parameter versions. The alternating
expansion implies cancellation for each genuine character fixed by a Weyl
element of negative imaginary signature.

For the remaining characters, `cartanOccurrenceRankOne` uses the rank-one
occurrence reduction. Parametrization realizes regular parameters on the
connected full slice. At nondegenerate singular data, `cartanLimitExistenceRankOne`
uses regular seeds and the tempered unitary realizations provided by the
connected limit induction theorem. The rank-one compact Cartan formula for
limits and regular character theorem supply the required occurrence.

See Harish-Chandra, *Discrete Series for Semisimple Lie Groups II* (1966),
Theorem 16, printed p. 96, and Knapp, *Representation Theory of Semisimple
Groups* (1986), Theorem 12.7, printed p. 436, Theorem 12.26, pp. 460–467,
and §XII.8, pp. 467–472.
