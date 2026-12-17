# The degree-four sum of two different Arthur lengths

This example applies Arthur §1.4 pp. 33–36, §1.5 pp. 45–46 and the block formula of AGIKMS Appendix F p. 220. It also illustrates the difference between testing on a determinant kernel and on the full component quotient.

## Automorphic input

Take the actual [constant cuspidal line on GL₁](../../Automorphic/ConstantRealizationProperties.md). For any number field automorphism $c$, pair its pullback with the original line by multiplying their scalar coordinates. In `constant_dual` the first coordinate is evaluated after the inverse arithmetic transport. Both finite and compact actions fix constants, and the transported real Lie generator still kills constants. Evaluation on the two unit vectors gives one. The [nonzero invariant pairing criterion](../../Automorphic/CuspidalInvariantPairingCriterion.md) gives contragredience. With the [unitary form](../../Automorphic/ConstantUnitaryForm.md) this constructs `oneClass c`.

`four c` is the elliptic GL sum $1[1]\boxplus 1[3]$. Its two indices `short` and `long` have the same cuspidal representation and different Arthur lengths. `indices` and `distinct` enumerate them without collapsing the labels. Their degrees are one and three.

## Even orthogonal calculation

Set $c=1$ and take the split even special orthogonal group in dimension four. The example is motivated by the orthogonal standard representation $1\oplus\operatorname{Sym}^2$ of the Arthur factor, of trivial determinant. The Lean calculation is on its block presentation. It uses neither an identification of the dual group centralizer nor a spectral decomposition.

`det_four` gives $D(x,y)=x+y$ in $\mathbf F_2$. A scalar multiple of the first coordinate vector lifts either determinant, so the determinant cokernel has one element. Thus `orbit_four` gives **orbit coefficient one** by direct computation. The determinant kernel is exactly the line of the common sign. Hence `plus_central` kills every vector in that kernel on the common quotient, and `selected_four` proves the connected selection condition for every restricted occurrence and every admissible system of pair factors.

## Calculation on the full quotient

Keeping the same two lengths with any $c$, the image of the short coordinate generates the common quotient. Indeed a vector of determinant one becomes central upon subtracting that coordinate. Thus `selected_full_four` checks only the product of local values on the image of the short generator. The comparison value is $r_{12}$, since the other block has length three and $\min(1,3)=1$. This computation keeps the pair of identical cuspidal classes in the root number. No value of the analytic root number is assumed in reducing the test.
