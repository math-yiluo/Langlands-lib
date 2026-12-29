# Global extension classes for the one-place comparison

The global return of the unipotent comparison uses Arthur, *A stable
trace formula I*, (8.1)–(8.2), pp. 104–106, and the regrouping of
Lemma 10.2, pp. 133–134. The relevant orbit calculation is (9.14) of
*On the transfer of distributions. Weighted orbital integrals*, pp. 91–94.
This module combines the two calculations at the **same** selected
positions.

## Representative computations

`GlobalRow` takes the `ProductIntegrals` for an ambient group and
its Levi at a base position. Its extension list realizes the elliptic
extensions of this datum. The ambient and Levi cocycles satisfy the
global datum conditions of `GlobalExtensionOrbits`. Neither is required
to be a global coboundary. The list coefficients are normalized by
`iLevi`, and the finite actions are realized on extension marks.

* At the base flag position of each pair and the base product position
  of the Levi, the fixed centres are identified with those of the
  respective transfers. `ambient` and `levi` use `GlobalWeights.order_eq`
  and the order formulas of `GlobalOrders`. After conjugation to the
  representative, `coefficient` gives the quotient of the Levi order
  by the ambient order for every extension.
* `StableFlags` compares ordinary integrals at the marked points and
  matches the stable recursions under the finite action. `stable` takes
  the preimage of the extension in the action at its classified pair.
  The orbit criterion supplies a group element carrying the marked point
  to this preimage. The matching identifies the two stable values, and
  `stable_at_flag` evaluates the marked one.
* `classesOfGlobal` uses `singletonModel` for the new place. It obtains
  factor equality from the comparison on spanning finite Hecke tests
  by `factor_at`, using the conjugacy measure statement and the raw
  families of the ambient group and its Levis. The ordinary class
  bijections and weighted orbital comparisons are inputs. The two
  representative computations give the coefficient and stable integral
  identities for `ExtensionClasses`.

## The family

`GlobalRows` requires selected positions and blocks, the column
comparison on those blocks, global orders and one `GlobalRow` per
Levi class. The requirement holds cofinitely for each case, at a
place where the case and its direct auxiliaries are ready.
`classes_of_globalRows` uses the memberships in the original family
for the proper Levis, keeps the given columns, and applies
`classesOfGlobal` to every class. This proves `HasClasses` under the
listed geometric, transfer and measure hypotheses.
