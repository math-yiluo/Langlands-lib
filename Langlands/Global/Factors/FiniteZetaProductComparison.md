# Cancellation of common factors from two completed zeta equations

`finiteZetaProductComparison` proves `FiniteZetaProductComparisonStatement`. At each place
of a finite set there are two pairs of rational functions, with nonzero direct function
in each pair. The two completed equations have a common outer factor in the direct
variable and a common nonzero meromorphic outer factor in the reflected variable.
If the constants on the reflected sides are `a` and `b`, respectively, then the two
products of local zeta quotients are proportional by `b/a` on a sufficiently large
real ray.

The proof cross-multiplies the equations on punctured germs, using the common direct
factor to give the same product on the left. The reflected outer factor is eventually
nonzero in each punctured neighborhood by `NonzeroMeromorphic.eventually_ne_zero`,
so it cancels there. The resulting equality involves only the four finite products
and the two constants. For sufficiently large real parameters their rational
denominators and the direct numerators avoid zero. Each such value of the four finite
products is then a value at a point of analyticity. Continuity and equality of the
punctured germs give an equality of values there. Division by the nonzero direct
values and expansion of the product of quotients yield the claimed formula.

The cancellation is the algebraic step in Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques* (1984), B.1.e,
printed pp. 80–81. The common outer factors in that application come from the
matching Euler factors and archimedean factors in the global functional equations.
