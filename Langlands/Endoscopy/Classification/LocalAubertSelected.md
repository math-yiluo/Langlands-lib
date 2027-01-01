# Assignment on the selected tempered overlap

This is a local form of the common packet argument for AGIKMS §5.4,
Theorem 5.4.1, pp. 102–103. It uses the tempered relations through the
specified degree, as provided by the tempered step of Hypothesis 5.1.1,
and separate geometric and virtual inputs. It does not assert existence of
the charts or of the virtual comparisons.

At a key that is both tempered and co-tempered, `FactorComparisons`
requires the determinant action on the existing packet in the even
orthogonal case and normalized virtual principal comparisons at the two
chosen factors of each split. `NormalizedPrincipal` compares the virtual
sum with the extended general linear trace through a common twisted
distribution. There is no packet identification in this input.

`assigned_of_products` first uses the product charts to span the supported
tests by common tests. On such a test both connected factors have principal
preimages. The factors are tempered by block inclusion. The tempered first
relation on each factor and its virtual principal comparison therefore
compute its connected value, with the beta factor transported along the
chosen twist. The tempered second relation at the key multiplies these
values in positive then negative order. The correction identity and the
ordered virtual comparison give the distribution of the constructed
packet. Linear independence, splitting into component tests and the
determinant action on the reference packet recover the occurrence bijection
and all pairings. Multiplicity freedom here comes from the tempered input at
the key and at the swapped source.

`at_selected` uses this argument at the ambient key and separately at
each of its two selected factors when tempered. At a selected tempered
factor `OverlapData` includes its own product charts and ordered virtual
comparison. Only normalized principal comparisons are used at the next
level. There is no recursion in the packet assignment. Off the overlap the
input `AssignedOutside` holds for the extension by `installed_outside`.
The sign and virtual identities are supplied for the family. Applying
`character_at` with the resulting side identities gives both relations,
the prescribed pairing and multiplicity freedom at the ambient key.
