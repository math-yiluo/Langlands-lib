# Finite components of the orthogonal family for a fixed central character

Flicker and Kazhdan, *Metaplectic correspondence* (1986), §28, p. 105,
use the components of discrete summands at two auxiliary places and at a
varying set of finite places in the spectral identity (20.1).
`KPTraceCoverData.exists_fixedCentreSpectrum` supplies local models for
an orthogonal family spanning all competitors in the fixed-centre version
of that argument. It does not assert that this family is nonempty or
satisfies a trace identity.

## A single place

`KPTraceCoverData.HasFixedCentreComponent` records an irreducible admissible
local model whose intertwiner images span a dense subspace of the summand,
with at least one nonzero intertwiner. It requires unitarizability, the
given coefficient action and the restriction of the adelic central character.
A proposition $p$ determines whether the same model must lift to an ordinary
representation satisfying a specified predicate $Q$.

`exists_fixedCentreComponent` assumes a discrete summand with the given
central action and, when $p$ holds, a lift satisfying $Q$. In this case choose
the covered model in the lift. The two identifications with the adelic place
factor induce the same topology, so `IsKPCharacterLift.change_split` gives
the lifting identity for the supplied splitting. Otherwise use the
[discrete finite component theorem](KPDiscreteFiniteComponentProof.md).
In both cases [isotypicity](KPTraceIsotypic.md) gives unitarizability and
genuineness, and [restriction to the finite centre](KPFixedCentreLocalTrace.md)
gives the action of the whole centre.

## Simultaneous models

Take the [orthogonal family](KPFixedCentreFamily.md) of genuine discrete
summands with the prescribed central action, elliptic at $a,b$ and lifting
to the cuspidal realization outside $T\cup\{a,b\}$. Its closed span contains
every such summand. Choose a model for each member at each finite place.
`FixedCentreOrdinaryCondition` specifies $Q$ where the lifting requirement
is active.

* At $a,b$ take the elliptic witnesses. The ordinary representation is
  essentially square-integrable. It need not be identified with the given
  cuspidal component by this argument.
* Outside $T\cup\{a,b\}$ take the witnesses lifting to that cuspidal component.
* At the remaining places in $T$ no lifting requirement is imposed.
