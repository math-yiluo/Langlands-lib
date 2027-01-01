# The involution in the recursive coefficient system

`PGL2CoefficientsStatement` specializes the coefficient definitions to one
rational representative in a `System.Parameters.CentralizerData`. It compares
the stable recursion of Mœglin–Waldspurger, vol. 2, VII.1.9–10 (pp. 767–769)
with the auxiliary expression of VII.3.2 (pp. 788–789) and the inverse order
in VII.5.8 (pp. 828–830). The numerical calculation on actual local integrals
without an abstract system is in `PGL2Regression`.

## Inputs to the specialization

`Standard` uses the matrix point of `PGL2Indices`, the dual and Weil
coordinates of `PGL2Endoscopy`, the character modules of `PGL2Tamagawa`
and the level coordinates of `PGL2Levels`. In particular $V$ contains the
real and dyadic places. The ambient group is a specified adjoint quotient
of $\mathrm{GL}_2$. The centralizer in the second system comes with the
isomorphism to the actual identity component in `D.model`.

The fields `Input.Parameters.coeff`, `Input.ordinary` and `Input.stableRows`
are supplied by a system. Their definitions permit arbitrary linear forms
and test coordinates. `Readout` makes the following requirements explicit.

* The system accepts factorizable tests in the fixed measure coordinates.
  `Tensor` uses smooth pullback at the real place and locally constant
  pullback at finite places, with support in the image of a compact set in
  each case. In the real K-space convention use the split component and
  extend by zero on the others, as in VI.1.1 (pp. 592–593).
* The torus has an identity row, and every stable test is continuous there
  along the filter of `D.rows`. Its **rational** coefficient for the identity
  is volume times evaluation at one, as in VI.2.2 (p. 624). The height of
  the anisotropic torus has no split direction, so this volume is its
  Tamagawa number in the measures of VII.4.1 (pp. 795–796).
* `Readout.rational` specifies VI.2.3(7) on the one rational orbit, with
  the previous torus formula applied inside the integral. For a pure tensor
  the orbital integral is a product of the integrals `neutralRow`, multiplied
  by the torus volume and divided once by the **rational** index (p. 626).
  The test and the stable rows below use the same `ProductMeasures`.
* `Readout.regular` specifies the orbital rows **away from zero**. In the
  chart $A_t=tI+M$, the inserted points approach the involution. Each
  coordinate eventually has $t\ne0$ and $1+t^2\ne0$. Its stable row has
  a single rational orbit by the field calculation and uses the square
  root discriminant of vol. 1, I.2.4 (p. 34). The zero branch of `regularRow`
  at a singular matrix is irrelevant to this germ.

These are hypotheses on a realization of the coefficient system. The
statement does not construct a global setting, arbitrary pinned parameter
maps or a realization of all its tests. It does not postulate the value at
the identity of the descended test or either stable coefficient comparison.

## From the rows to the two answers

The two rational classes of interest are the class of $[M]$ in the ambient
group and that of one in the torus. Each is the only rational class above its
own stable parameter. For the first this is the transporter calculation of
`PGL2Indices`. For the second the untwisted identity is fixed under all
conjugations. Both occurrences are quasi-split inner. In the coordinates of
`PGL2Endoscopy` every elliptic datum has full dual, so `Input.Included`
leaves both lower families empty. The recursion therefore recovers the
invariant sum at each of these two parameters.

Choose the test produced by `PGL2GermStatement` in every coordinate and
write $J$ for `orbital h m`. The rational coefficient then gives
$2^{-1}\cdot2J=J$. For the stable descent, `D.matching` identifies the
regular rows on the two sides as in vol. 1, I.4.8–9 (pp. 85–90). On the
chosen tensor these rows tend to $J$ by `PGL2ProductStatement`. The
nontrivial filter of `D.rows` and continuity on the torus give the value
$J$ at one. Applying the torus coefficient to a lift of this stable class
thus gives $2J$. The lift is a right inverse to projection, so the choice
of lift has no effect here.

The two Tamagawa numbers are each two. Hence `DescentXi.base` evaluates to
$2J$. Ellipticity follows from the trivial split components of the adjoint
ambient group and the anisotropic torus. The level test passes and the
fixed order is two, so `D.auxiliary` evaluates to $4J$. This differs from
the recursively defined $J$ since $J>0$. When the single centralizer and
outside data extend to choices for all parameters, `DescentReciprocal.value`
evaluates to $J$ and `DescentNeutral.OnSupport` fails. The final negation
of `VII32Statement` is conditional on precisely these system hypotheses.
No existence of such simultaneous choices follows from this specialization.
