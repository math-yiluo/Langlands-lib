# Integral points acting on the grades at the origin

The compact action on graded Lie spaces in Waldspurger,
*Endoscopie et changement de caractéristique*, §§2.1–2.3, can be
expressed for the actual integral points of the model used for the
characteristic function in the introduction to *Changement de
caractéristique et intégrales orbitales pondérées*. This module
specializes the action constructed in `FacetModelImage`.

Fix an integral local Levi datum and a word expansion for a primitive
test pinning of the ambient group. Assume the good characteristic and
rank bounds. By `testFixer`, the identity on rational points identifies
the model subgroup with the full fixer at the origin. This is the
multiplicative equivalence `TestPinning.integralEquiv`.

Suppose the chart realizes a transport $t$ and choose rational coordinates
$f$. Then `TestPinning.integralPerm` sends each integral point to the
family of permutations it induces on $t.\mathrm{grade}(0,d)$ for all
rational $d$. It composes `integralEquiv` with `f.gradePerm` using the
leading coefficient range theorem at the admissible origin.

* `finite_integralPerm_range` gives **one finite image for all depths**.
  The equivalence leaves the image unchanged. Apply
  `finite_gradePerm_range` with compactness from `fullFixerTopology`
  and openness of the simultaneous kernel from `kernelOpen`.
* `integralReduction_smul` expresses equivariance on the given integral
  Lie lattice at depth zero. It applies `gradePerm_reduce` to the
  representative in the chart lattice.
* Given any full reduction to a residual group,
  `mem_integralPerm_range_iff` characterizes a family in this image by
  the existence of a single residual element acting as prescribed at
  every depth. Lift each grade element to compare the permutations by
  equivariance. In the reverse direction lift the residual element to
  the full compact, which consists of integral points.
* Consequently `integralPerm_range_eq` identifies the two permutation
  images when a `CommonModel` at the origin is given. This only uses
  surjectivity and compatibility of the two reductions. The residual
  group may act with a kernel.
