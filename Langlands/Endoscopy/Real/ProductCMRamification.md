# A CM axis from an odd valuation

`ProductGlobalization.CM.Radical E p` records a base element `a` of odd
order at a finite place `p` and a square root `b` of `a` in `E`. Both
are nonzero. For a quadratic CM extension of a totally real base this
alone supplies the data of `CM.Axis` at the unique prime above `p`.
This is an arithmetic criterion for the one-place sign correction of
`ProductCMCharacter`. It does not assume that the base is presented as
the maximal real subfield of `E`.

## Ramification

`order_inclusion` computes the normalized order of the image of a
nonzero element of the base completion by applying the logarithm to
`FiniteExtension.valuation_completionMap`. The order is multiplied by the
ramification index. On the diagonal image of `b` at any place above `p`
we therefore have

\[
  2\operatorname{ord}_q(b)=e(q/p)\operatorname{ord}_p(a).
\]

The odd factor on the right rules out index one. The index divides the
positive local degree, which is at most two by the sum of local degrees.
So both numbers are two and `b` has odd order. The degree-two place is
unique and hence fixed by conjugation. These arguments use no restriction
on the residue characteristic.

## Fixed elements and the sign

`CM.conjugation` expresses complex conjugation over the given real base
using `NumberField.CMExtension.equivMaximalRealSubfield`. The two-element
Galois group consists of the identity and this automorphism. By
`ideleGaloisDescent`, an idele is fixed precisely when it comes from the
base. Projecting an included idele and applying `order_inclusion` at the
ramified place proves `Radical.even_of_fixed`.

Since `b²` comes from the base, `b` divided by its conjugate has square
one. If the ratio were one, the diagonal idele of `b` would be fixed,
contradicting its odd order. The ratio is therefore minus one.
`Radical.axis` assembles these facts, and `Radical.liesOver` records the
relation to the specified base prime. The construction assumes the
quadratic CM extension and the radical, independently of the torsion
order needed for `CM.globalize`.
