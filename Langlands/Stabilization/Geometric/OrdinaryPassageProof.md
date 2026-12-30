# Proof of the ordinary geometric comparison

`ordinaryPassage` proves `OrdinaryPassageStatement`, following the two
steps of Arthur, *A stable trace formula I. General expansions*, §10,
pp. 137–141.

Remove `extra` from each exceptional set. The union of the resulting sets
lies in $V$. A place outside both reduced sets either lies in `extra`
or is outside both original sets. Thus `level_reduced` applies the given
local hypotheses with precisely the condition required for the reduced
sets.

Use `ordinaryLevels` for the given solution. It gives local variation
and coverage of the extended domains from the geometric criteria.
Apply `leviCoefficientFormula` with `endoscopicLevelForms` to the
reduced sets, these two properties, discreteness and the level inputs.
This yields (10.10) and (10.11) at each index. For a fixed part,
`discreteIndices_part` gives finite sets of contributing indices in
both bases. Intersect the eventual conditions over the first set and,
for a quasi-split group, over the second. This gives one threshold
for all the included indices of the part. At an index in `ΔE` outside
`Δ`, every summand of the proper stable row vanishes by the definition
of `OrbitalLevis.stableTerm`. Hence (10.11) identifies the orbital
coefficient `b` with `fullStableRow`, and their difference is zero.

For Corollary 10.4 assume `Products` and `GlobalOne` in addition.
Use the elliptic support furnished by `ordinaryLevels`
to construct `ordinaryData`. Combine the restriction properties of
products with the elliptic comparisons on the group and its proper
Levis at a common sufficiently large level. These give the support and
comparison hypotheses of `geometricCorollarySupport`. Apply it to the
same solution with its induction and transfer laws. This gives the
coefficient identities, the equality of the two series, stability and
the assertions on parts. Finally, compose the equality of series with
the identification of the invariant series with the original invariant
form in the orbital criterion.
