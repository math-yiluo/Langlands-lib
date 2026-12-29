# Agreement on equisingular support and the unit multiplicity case

`ArthurEquisingularLaws` gives two applications of the normalization
calculation of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.2(1)–(2), pp. 185–186, and II.1.5(1)–(2),
pp. 194–196. The support conventions are those of II.2.3,
pp. 262–263, II.2.10, pp. 273–274, and III.1.1, p. 314. The
comparison uses the unit system of II.1.9, p. 212, the invariant
recursion of II.1.6, pp. 197–198, and the stable recursion of
II.1.10(8), pp. 217–218. On the other side it uses Arthur,
*A stable trace formula I. General expansions*, §6, (6.2)–(6.3),
pp. 83–84, with the centre index on p. 81.

## Support and point calculations

Every geometric distribution in the sum of the ambient strongly
regular subspace `regularGeom` and the subspace `equisingularSupport`
over rational equisingular semisimple classes has a carrying set
contained in finitely many rational orbits whose entire closure
satisfies $|\det(1-A_y^{-1})|_F>0$. Here $A_y$ acts on the radical
Lie algebra and the absolute value is residue-normalized. This
assertion permits nontrivial unipotent parts.

For the measured comparison take an untwisted quasi-split triplet,
the unit weights, a measured presentation, and the MW noninvariant
row `P.weighted g` of the point family. The two sufficient conditions
at a point in the statement are as follows.

* Under `Z` the radical Jacobian is positive and each designated
  correction root subgroup is outside the extended centralizer Levi
  in the sense of noncontainment. Then the correction root set is
  empty.
* Under `Y` the residue characteristic exceeds six, the centralizer
  roots are partitioned by their indivisible positive strings,
  and characters respect positive multiples. No seventh multiple
  of an indivisible ambient restricted root occurs. This last
  hypothesis gives the bound needed for the unit calculation
  of II.1.9, pp. 212–213, here applied to the residual factors of
  II.1.5.

In either case the actual Arthur perturbation sum converges to the
MW row on the corresponding generator. The point values agree with
the same orbit measure, square root discriminant, and half imaginary
parameter in the root products.

## Comparison of stable equations

Let $H$ lie in the indicated sum of support spaces and assume the
root subgroup condition wherever the Jacobian is positive. Alternatively,
let $H$ be arbitrary and assume `Y` at every point. In both cases
require that the other noninvariant row realize `arthurWeightedJ`
on the indicated generators. Then the two noninvariant distributions
agree on every geometric input in $H$.

For matched smaller elliptic terms and compatible proper Levi
subtractions, the MW stable integral consequently agrees with
every solution of Arthur's equations on $H\cap D_{\rm geom}^{\rm st}$,
including the dual Haar line of the Levi and the Haar line on tests.
The support case uses no lower bound on the residue characteristic.
The general singular comparison with its residual terms is recorded
in `ArthurMeasuredLaws`.
