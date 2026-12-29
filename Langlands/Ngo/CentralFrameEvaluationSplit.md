# Central values at a toral lift

`Langlands.Ngo.ToralTwist.KostantPair.central_formula` evaluates the split
cameral comparison on a point of the regular centralizer. Assume good
characteristic, an action representing the adjoint action, a characteristic
map and a Kostant section for the split pinning. Write $R$ for the toral
coordinate algebra and $R^W$ for its invariant subalgebra. A toral lift
$x:R\to C$ makes the $k$-algebra $C$ a test over $R^W$ by restriction.

Suppose the projection of a centralizer point $z$ to the group is the image
of a torus point $t$, and this image lies in the functorial centre. For each
character $m$ of the pinned split maximal torus, `Cameral.IsComparison.center`
identifies the underlying ring element of the comparison value $j_C(z)(m)$
with $1\otimes m(t)$ in $R\otimes_{R^W} C$. Thus `projection_formula` can
compute its image under any function sending $1\otimes d$ to $d$.

The lemma `at_lift` supplies the restricted algebra structure and verifies
compatibility of the scalar tower using that $x$ is a $k$-algebra map.
By `Cameral.evaluation_tmul`, evaluation at $x$ sends $1\otimes d$ to
$x(1)d=d$. Applying this to the comparison value gives $m(t)$ in $C$.

To make this argument uniform in the test algebra, `comparisonValue`
extracts the underlying element and `Projects` expresses the projection
condition by heterogeneous equality. The source of the projection depends
on the test. For `testAt` and for the explicitly restricted algebra the
source is $\operatorname{Spec} C$ in both cases. The lemmas `to_pr` and
`from_pr` convert between the two forms of equality at these tests.
