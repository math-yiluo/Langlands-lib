# Discrete series and limit characters on elliptic Cartans

`discreteSeriesCartanCharacter` combines the alternating expansion, the two
prescribed numerator formulas, vanishing for negative stabilizers and occurrence
for genuine characters without such stabilizers.

`cartanExpansion` uses the semisimple parametrization and compact central
product to obtain the models used in the alternating formula. The two
numerator theorems handle the regular and limit parameters. Vanishing follows
from cancellation in the alternating expansion.

For occurrence, choose the differential of the genuine character. A regular
differential gives a discrete series by regular parameter realization on the
connected full slice. For a singular differential the absence of a negative
stabilizer yields a nondegenerate parameter there. `cartanLimitExistence`
combines the regular seed furnished by parametrization with the unitary
realization from connected limit induction. The compact Cartan formula for
the limit and induction from the identity component give the required nonzero
coefficient. Uniqueness of the differential gives the two implications about
the type of the witness.

See Harish-Chandra, *Discrete Series for Semisimple Lie Groups II* (1966),
Theorem 16, printed p. 96, and Knapp, *Representation Theory of Semisimple
Groups* (1986), Theorem 12.7, printed p. 436, Theorem 12.26, pp. 460–467,
and §XII.8, pp. 467–472.
