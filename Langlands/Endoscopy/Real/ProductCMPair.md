# Local character pairs for orthogonal planes

`CM.AuxiliaryField.LocalPair` describes two quasicharacters of the base
completion attached to a Hecke character of the quadratic CM field.
It records the character identities expected in the finite part of
`ProductGlobalization.FiniteCondition`. The construction does not identify
a standard transfer or prove an assertion about induced representations.

## Existence

For a totally real base, `AuxiliaryField.localPair` takes a character with
`CM.Realized` and trivial restriction to the base ideles. These hypotheses
occur together in `CM.Family.globalize`. The sum of the local degrees
is two. Thus there are two places of degree one in the split case and a
unique place in the nonsplit case.

* At a split place, enumerate both places above it and pull back their
  characters by scalar inclusion. Both are unramified. Applying the
  restriction hypothesis to an idele supported at the base place computes
  their product as one, the local quadratic determinant.
* At a nonsplit place, `norm_pullback` identifies the upper character with
  the pullback of an unramified order character. The order parameter is
  `sign m` at the selected prime, by `Radical.order_norm`. Elsewhere
  conjugation fixes the unique place, so `Realized.other` gives the trivial
  character. By `norm_fibre`, two base characters have equal pullbacks
  exactly when they agree or differ by the quadratic determinant. Indeed
  their quotient is trivial on the local norm group, the kernel of the
  determinant, and the only complex characters of a group of order at most
  two are the trivial character and the possible sign. Taking the order
  character and its determinant twist gives the required product because
  its square is trivial.

## Ramification

In both cases a coordinate ramifies exactly when it has index one and the
field ramifies. `Family.localPairs` makes simultaneous choices.
`Family.localPairs_sparse` bounds the number of ramified occurrences by
one at each base place, counting both the plane and its coordinate. For a
finite indexed family, `Family.mem_exceptional_iff` identifies the union
of the field ramification sets with the places where a ramified coordinate
occurs. Thus this exceptional set works independently of all weights.
