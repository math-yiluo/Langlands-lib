# Lie coordinates for a restricted norm-one group

`Langlands.GroupScheme.weilNormOneLie` proves `WeilNormOneLieStatement`.
Let $H$ be the reduced-norm-one group of the central simple $E$-algebra $A$,
and write $G$ for its Weil restriction along $E/k$.

First, extending a tangent of $G$ from $k$ to $E$ and applying Weil evaluation
gives a semilinear map to the tangents of $H$. The proof constructs the map
from `lieKernelMapLinear`, the inverse of `Lie.kernelBaseChangeLieEquiv` and
`Lie.targetMapLieHom`. Each of these maps preserves the bracket. Bijectivity
is `Geometry.Building.weilLieEvaluation_bijective`.

To identify this map on points, `eval_point` follows the dual-number argument
in `Langlands.Geometry.Building.TameDescent.WeilRestrictionRoots`. The two
comparisons of base-changed points agree by projection to the original group.
The formula `weilEvaluation_affinePointMap_of_tower` then expresses evaluation
by the coefficient map
\[
  E\otimes_k k[\varepsilon]\simeq E[\varepsilon],\qquad \varepsilon^2=0.
\]
Composing the semilinear map with `CentralSimpleUnits.normOneLie` gives the
$k$-linear equivalence with the reduced-trace kernel and identifies the
bracket with the commutator. Naturality of the tensor description of units,
the displayed equivalence, and `UnitaryPoints.tensorEquiv` transport the
norm-one tangent formula back to $k$. Thus the tensor of a ground-field
tangent $x$ is $1+\varepsilon\otimes i(x)$, where $i$ denotes the resulting
linear map into $A$.

Finally, `extend_point` proves the formula over an extension $L/k$ by tensor
induction. On $a\otimes x$, `Lie.kernelScalarExtension_tmul` changes the
coefficients of the original point and then scales $\varepsilon$ by $a$.
The tensor description is natural for each of these operations. For a sum,
addition of tangents multiplies the points, and
$(1+\varepsilon X)(1+\varepsilon Y)=1+\varepsilon(X+Y)$ completes the induction.
