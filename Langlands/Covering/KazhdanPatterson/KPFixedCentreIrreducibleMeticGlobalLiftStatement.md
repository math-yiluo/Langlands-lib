# The finite-place global lift for irreducible metic components

`Langlands.KazhdanPatterson.KPFixedCentreIrreducibleMeticGlobalLiftStatement`
is a specialization of the theorem in §28 of Y. Z. Flicker and D. A. Kazhdan,
*Metaplectic correspondence* (1986), pp. 104–106. It uses their central character
convention on pp. 53–54 and in §18, and their treatment of relevant representations
in §27.3, p. 103. It states the assertion without proving it.

## Which representation is metic?

At **every finite place** `v` the premise is
`IsKPIrreducibleMeticLocalComponent n S v (e v)`, defined in
[`KPIrreducibleMeticLocalComponentLiftStatement`](KPIrreducibleMeticLocalComponentLiftStatement.md).
A single `τ` realizes the component after transport by `e v`, satisfies
`IsKPMeticRepresentation n τ` and is irreducible. Thus the normalized induction
with the prescribed restrictions on its block central characters is itself
irreducible. This implements the block test on the irreducible representation
to which §27.3 applies the correspondence.

This is the sole premise changed from
[`KPFixedCentreGlobalLiftStatement`](KPFixedCentreGlobalLiftStatement.md).
`IsKPIrreducibleMeticLocalComponent.toMetic` forgets irreducibility. The converse
would require an additional argument. In fact, a surjection onto the component
preserves the witness condition by precomposition, and the original block test
can be imposed on the source of the surjection. See the exact quotient formulation
in [`KPMeticComponentComparison`](KPMeticComponentComparison.md). A separate
irreducible witness at each of three distinguished places cannot by itself
supply one satisfying both tests at every finite place. No arithmetic
counterexample is asserted here.

## Hypotheses and conclusion

Take the same number field, cover of rank `r' + 1 ≥ 2`, coefficient character,
completion identifications, and nonzero finite right-invariant quotient measure
as in the fixed-centre statement. The cuspidal realization `S` is trivial on the
split centre and spherical at infinity. Besides the meticity condition above,
there are three distinct finite places `u i` with irreducible essentially
square-integrable components, supercuspidal at `u 0`. Fix the ordinary idele
class character `ω` of `S` and a compatible genuine character `Ω` of the full
covered centre. `IsKPCompatibleCentralCharacter` includes continuity and unit
modulus, the kernel and quotient restrictions, and the scalar power identity at
all places in the sections specified on the fixed-centre page.

There is a discrete genuine subspace `V` of the quotient `L²` with central action
`Ω` lifting to `S` at every finite place. Every discrete genuine subspace `V'`
with that same action, lifting to `S` at all but finitely many finite places and
elliptic at `u 0` and `u 1`, equals `V` as a subspace. The local character relation
is Zou (2023), §3.1 (3.2), as in [`KPCharacterLift`](KPCharacterLift.md).
This conclusion makes no comparison between different covered central characters.
