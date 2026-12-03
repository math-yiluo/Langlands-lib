# Cancellation of a cleared permutation sum on equality hyperplanes

`intervalCoordinatePairs` indexes pairs of labels from two intervals by a
prescribed difference of their reference parameters. If the two label sets
are disjoint and the parameters are distinct within each interval, two different
pairs at a fixed difference have disjoint endpoints. If the images of the two label
sets are the full integer segments, mapping to the parameter values identifies the
pair count with `intervalDifferencePairs` for those segments. Thus one can count
the pairs with differences zero and one while keeping their coordinate labels
for the permutation action.

For a finite sum indexed by permutations, suppose right multiplication by an
equality-pair transposition preserves the index set and takes each summand to
its negative at equal coordinates away from the difference-one poles. The
proof applies `Finset.sum_involution` on that hyperplane. This makes the
cleared sum zero where the clearing product is nonzero.

The cleared sum is supplied as a continuous extension of the product of the
sum with the difference-one factors on an open neighbourhood in the complex
coordinate space. To get zero even at points where this product vanishes, the
proof uses dilations of the parameter approaching the identity. They keep the
two coordinates equal and eventually stay in the open neighbourhood. Each
difference-one factor is nonzero for all sufficiently close dilations with
multiplier different from one. The result follows from continuity of the
cleared sum along this line.

In Mœglin–Waldspurger the summands are the Weyl terms after changing to the
ambient coordinates of §III.2. Their sign reversal on an equality hyperplane
uses the scalar and normalized intertwining identities there. The result
above supplies the finite pairing and the continuity step for these inputs.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section III.2, pp. 653–656 (PDF pp. 50–53), from the definitions of the pair
sets through the division by the coordinate equality factors.
