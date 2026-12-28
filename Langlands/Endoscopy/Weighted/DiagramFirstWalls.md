# From the first group to the reference value

This is a derived reduction for the comparison of Mœglin–Waldspurger I.6.3 (13), p. 164. It constructs the wall tests at the simple generators and identifies the relative constant as the inverse of the cup value of the original words at the reference action.

## Inputs

`PairTori.FirstWalls` uses the root descriptions of the centralizer and first group, folding, and absolute coordinates of the two points up to boundaries. On the geometric side the point has the prescribed value on characters pulled back from the quotient. On the dual side the point evaluates on the coroot lattice by the endoscopic element. The geometric root has exponent one on the root norm. The logarithmic root uses either sign on the coroot norm, and the logarithmic coroot exponent is odd. Twists agree with the based twist up to inversion.

There is a permutation on the absolute indices for every symmetry, lifting its pullback on restricted roots and giving the pullback of logarithmic characters. Each simple generator is assigned a root of the first group with positive direction, acts by the corresponding barred reflection and has a Weyl lift giving the two specified lattice actions with trivial scalar actions.

## Calculation

`geom_value` and `dual_value` remove the boundary shifts because the signed characters kill differentials. The two norm lattice identities identify the resulting values with the geometric norm and the dual norm up to the allowed inversion. For each generator, `chamber` obtains an adjacent chamber from its barred reflection. `lift_eq` uses the restricted action in that chamber to identify the given Weyl lift with the product of the highest-root reflections.

`Representatives` takes the absolute wall representatives in these chambers for fixed geometric and dual sections. `Representatives.wall` uses the first-root criterion on the point values and the action identities just proved. `Representatives.blocks` supplies all three conditional tests from these data. This constructs the signed model for a reference cup and a compatible trace and coefficient action.

`Representatives.relative_raw` applies the signed reference calculation to this model. It still requires the placed words, reference cup, field action, point values, Weil expansion, adapted splitting data, the logarithm and pairing compatibilities, continuity and sign hypotheses, and trivial characters at the asymmetric roots. The output is a value on the two uncorrected cycles pulled back along the reference action. No vanishing of this cup or existence of the absolute representatives is asserted here.
