# Irreducible quotients of finitely generated Harish-Chandra modules

`GKModule.irreducibleGKQuotient` gives a surjective intertwiner from a
nonzero finitely generated Harish-Chandra module to an irreducible one.
This is the algebraic quotient step used, for example, on parabolic
coinvariants in Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition,
Chapter IV, Lemma 3.4.

The proof uses the universal enveloping algebra action and orders its
proper submodules that are stable under the compact group. The supremum
of a nonempty chain is its union and is stable under the compact action.
Finite generation makes the top submodule compact in the submodule lattice,
so a chain of proper submodules has proper supremum. Zorn's lemma gives
a maximal member. A jointly stable subspace of its quotient pulls back
to a compact-stable enveloping submodule, since the map to the further
quotient intertwines the enveloping actions. Maximality makes that
subspace zero or the whole quotient.
