# Arithmetic rows and the original test factors

This is a criterion for the return to the original archimedean set in
the argument of Arthur's *A stable trace formula III*, §9, pp. 130–131.
The calculation at an added place uses the representative classes of
*On the transfer of distributions. Weighted orbital integrals*, proof
of Lemma 9.2, pp. 91–94, and the weighted comparison of *A stable trace
formula I*, §8, (8.1)–(8.2), pp. 104–106. The spanning and arithmetic
conditions below make explicit the inputs to this implementation of
the return.

## At the added place

`IdentityFamily.OrbitTests` fixes an identity case before removing a
finite set of places. For each remaining place where the original and
its auxiliary cases are ready, choose positions and blocks together.
They must satisfy three conditions.

* Tests with families of matching original factors span the original
  space. Here `Blocks.Families` includes detection for a nonzero flag
  outside the visible reference set, and the alternatives for terms
  outside the chosen positions. The test laws use the transfer of the
  original case. Stability uses the tensor data of the ready level.
* The orders at the chosen positions are the global orders of the
  transfer data, as specified by `GlobalOrders`.
* For each Levi class use `ArithmeticOrbit` on those blocks. This
  includes the measured products, extension enumeration, centre and
  coefficient comparisons, conjugation tests and arithmetic tests at
  representative flags.

`globalRows_of_orbits` applies `columns_of_families` to the spanning
set and uses `members` at the original case and every auxiliary case.
The raw families and conjugacy measure criterion then give the rows
via `ArithmeticOrbit.globalRow`. The construction never combines data
from different choices of blocks or takes a common exceptional set
over an infinite family of identity cases.

## Rank induction

`InductiveData.simultaneous_of_orbits` uses the proper transfers of
the shift inputs at each bound for the column calculation. After
constructing the rows it invokes `InductiveData.simultaneous`. The
smaller-group hypothesis is that of (1.4)–(1.5) at each retained group
in the original system. The result includes uniqueness of the solution
and both coefficient comparisons at all its settings. It requires the
coefficient inputs, inductive data with regular intervals, the above
tests at every bound, and the raw lift, restriction, conjugacy measure,
induced measure and interpolation statements.
