# Products of adelic tests and their orbital functions

The geometric comparison of Flicker–Kazhdan (1986, §§8 and 18) uses products of local functions. This module derives the corresponding products on normalized orbital representatives in the determinant norm one and split-centre conventions.

`IsLinearProduct` asks that on matrices integral off a sufficiently large finite set the linear function be the product of its local factors over that set. Every adelic matrix is integral at almost all places. Enlarging the set to include a specified place gives the support implication `IsLinearProduct.support`. In `IsLinearProduct.orbit` the scalar used to normalize the conjugating matrix cancels in each conjugation. Enlarging the set to contain the nonintegral coordinates of the rational matrix makes the product formula applicable to all those conjugates.

`IsCoverProduct` is the analogous condition after mapping a restricted family of lifts to the cover modulo the split centre, with integrality expressed by the lifted levels. `IsCoverProduct.orbit` uses a fixed restricted representative of the rational power lift. The local sections on the coordinates of the conjugating matrix give a restricted family projecting to that matrix. Outside a sufficiently large set both the fixed lift and the conjugating sections belong to the lifted levels, as do their conjugates. The formula for `kpTraceProjectedOrbit` on representatives gives the desired product.

Both orbital results assume measurable local quotient functions with the stated values on representatives. Neither requires a choice of quotient measure.
