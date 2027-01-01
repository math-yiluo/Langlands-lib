# Endoscopic jumps on the split and compact Cartans

`RealEndoscopicJumpStatement` is the chart implication of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.4.3, p. 1043,
with the argument of IX.4.4–5, pp. 1044–1062. The setting is one simple
real root on a component of a K-space and a fixed test function. Write $I$
for the endoscopic weighted orbital function, and $L,K$ for the larger Levi
functions in the split and compact coordinates respectively. The conclusion
is `W.JumpFormula (W.modified I L) K W.coefficient`. For every symbol $U$
the split derivative of

$$ I(X)+|\check\alpha|\log|\alpha(X)|L(X) $$

and the compact derivative of $K$ with symbol $C(U)$ have both one-sided
limits. Since $C$ is a linear equivalence this includes every compact
symbol. Even split limits agree. For odd $U$ the right split limit minus
the left split limit equals $2^{1+c(\eta)}\pi i|\check\alpha|$ times the
right compact limit and its negative coefficient times the left one.

## Transfer and local hypotheses

The inputs include the ordinary, stable, inversion, factor, averaging,
calculus and index statements of the corresponding `Real` modules.
`EndoscopicWall.Data` specifies what is required to apply them.

* `WallDiagrams` supplies a Levi `KDiagram` and an ambient `KDiagram`.
  `Compatible` requires transfer of orbital rows, injectivity of the
  lift of inner forms, a section over the larger Levi quotient `T`,
  descent of factors, their restriction on split forms and the pairing
  hypothesis for the other forms. These are the geometric inputs of
  IX.4.4 and IX.4.5 (15)–(17). A parameter is a pair $(j,s)$ of a stable
  Levi row and an ambient parameter over that row. `inverse` uses the
  inverse of the central factor limit on the original component.
* The stable functions use a system satisfying `StableWall.InductionData`.
  Each parameter has a `WallKernel` and a coroot length comparison as on
  pp. 1050–1052. `coeff` is the inverse order of the first kernel. `block`
  sums a single coset with the inverse order of the third kernel.
* `Split.expansion` takes (1), (4) in the form (8) before identifying the
  coefficient of the logarithm. The smooth remainder contains contributions
  from toral centralizers and the smooth changes due to $\log n(s)$ on
  p. 1049. Smoothness on the punctured chart and the parity and symbol
  transport rules from IX.3.1 and IX.4.4 (4) are hypotheses. The latter
  compare individual differentiated summands on the split ray.
* `Split.induction` gives the value of a single larger Levi block by the
  equisingular transfer and commutation with induction on p. 1052.
  `Evaluation` requires simultaneous realization of the larger Levi value
  and those row values on a common Levi test class, with the continuous
  extensions of IX.4.4 (1). The class and evaluation point may depend on
  the split argument. This is the orbital evaluation input for applying
  inversion after induction.
* `Compact.chambers` requires both chamber limits and the compact odd
  antisymmetry from equisingular descent and orbital regularity on p. 1054.
  `Compact.transfer` gives each differentiated larger Levi block using the
  transfer factors of IX.4.5 (11)–(13) and pp. 1056–1057. Its columns are
  indexed by the inner form, each with its own compact lifts and inverse
  component index. `lifts` and `oriented` use the geometric surjection,
  distinguished fibre and two possible orientations from (19).

This statement leaves construction of the geometric charts and verification
of these transfer and regularity hypotheses for given groups to the
application. The logarithmic cancellation, projection of the compact sum
and comparison of split and compact limits follow from the listed inputs.
