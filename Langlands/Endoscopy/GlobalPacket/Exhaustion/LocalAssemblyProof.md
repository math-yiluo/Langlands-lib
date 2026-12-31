# From level identities to the realized packet comparison

`localAssembly` proves `LocalAssemblyStatement`. For each parameter, use
the test family theorem above the initial set of the local packet. The
adelic model theorem supplies completing factors for the given local models.
Apply it with this family and the specified symmetries. This gives actions
on every restricted occurrence and proves `LocalPacket.Realizes`. Choose
these actions for all the parameters.

Use the slice factor theorem to extend the Haar measures specified on the
initial places. The lemma `transfersOn` restricts the transfer assumption
to each chosen slice. Its level satisfies both inclusion conditions, and
the level representative equals the underlying symmetric test.

* In the elliptic case form `EllipticData` from the supplied list, the lift
  orbits and the translating element. Use the prescribed character at the
  translated element for the sign. For each separated presentation the
  transfer hypothesis gives a matching tuple. Take the local value on a
  lift to be the given sum of pairings times local traces. The normalized
  formula in `EllipticAt` then gives the stable component exactly, with all
  additional scalars equal to one.
* In the proper case restrict the two expansions directly to the level
  representatives, keeping the same component data and proportionality.

These comparisons, the local completions and realizations, and the two
unramified conditions give `SlicePresentations`. Apply the slice assembly
result to the occurrence models with the chosen actions. This yields the
matching and discrete comparison for that same choice.
