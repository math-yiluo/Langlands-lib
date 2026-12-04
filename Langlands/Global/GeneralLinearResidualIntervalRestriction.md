# Restriction of the cleared permutation sum to the interval plane

The difference-zero pairs from two aligned intervals determine the coordinate
equality hyperplanes. Distinct equality pairs have disjoint endpoints, so a
single-coordinate direction for one pair is tangent to the hyperplane of the
other. The permutation pairing and continuity give vanishing of the cleared
sum on each hyperplane. Holomorphic division then expresses it as the product
of the equality factors times a holomorphic map `D`.

On the interval slice, each coordinate in an interval translates by the same
centre displacement. The product of equality factors restricts to the
centre difference to the power `|J₀|`. The product of the difference-one
pole factors restricts to the same difference to the power `|J₁|`.
Consequently the restriction of the sum multiplied by the centre difference
to the power `|J₁| - |J₀|` (truncated at zero) agrees off its zero set with
`D` multiplied by the centre difference to the power `|J₀| - |J₁|`
(also truncated at zero). The latter expression is holomorphic throughout
the slice. The labelled interval count identifies the first power with one
when the second segment precedes the first in the linked orientation, and
with zero otherwise.

This is the restriction and excess-pole calculation in the principal lemma
of Mœglin–Waldspurger. The Lean theorem takes the holomorphic cleared sum and
the sign reversal of the summands as hypotheses. It treats one pair of
intervals in the ambient neighbourhood.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section III.2, pp. 655–656 (PDF pp. 52–53), equation (7) and the restriction
following it.
