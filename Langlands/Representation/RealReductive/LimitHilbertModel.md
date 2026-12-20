# Changing Hilbert models of limits of discrete series

`HasLimitModel` says that a given Harish-Chandra module is equivalent to
the module of a Hilbert limit with specified Cartan, parameter and positive
system. The Hilbert model and the algebraic module may have carriers in
different universes. The definition separates the choice of model from
the representation data in the downward translation description of limits.

For a connected group `HasLimitModel.realize` shows that any Hilbert
representation with an equivalent module is a limit with those data.
This needs a change of the witnesses for the translation description,
since the definition of a limit places the regular discrete series and
the finite translation factor in the universe of the limit itself.

* An irreducible discrete series is separable by second countability of
  the group. `IsDiscreteSeriesOfParameter.exists_model` realizes it in
  the desired universe. The isometry transports irreducibility, unitarity
  on the norm-one subgroup, square integrability of the coefficients and
  the character trace identity. Thus the same character formula witnesses
  the parameter. The intertwiner gives an equivalence of modules.
* The finite factor is admissible by finite dimensionality. Its irreducible
  module with a specified bottom vector has a Hilbert model in the same
  desired universe by `exists_hilbertBottomFactor_of_irreducible`.
* Tensor the two module equivalences using `tensorCongr`, then restrict to
  the generalized central block for the target parameter. The downward
  translation criterion now gives the limit condition in the new model.

In particular `IsLimitOfDiscreteSeries.exists_model` applies the result
to a separable realization of any irreducible limit. For unitary limits
with the same data and the first one irreducible,
`IsLimitOfDiscreteSeries.isometricEquiv` moves the first into the universe
of the second, applies `hasUniqueLimitModule` there and uses the resulting
module equivalence to obtain an isometric intertwiner of the original
representations.
