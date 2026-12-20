# Support and stabilizer volumes on a regular model tower

`RationalLie.regularModelTowerStatement` proves
[`RegularModelTowerStatement`](RegularModelTower.md). Its two parts use
embeddings of the same torus $T$ for different purposes. A toral
representative witnesses geometric conjugacy for the support implication.
The volume test uses the given rational stabilizer embeddings. The two
embeddings may differ.

## Support under rational conjugation

Fix a point $x$ at one node and write $K=F^{\mathrm{sep}}$. Suppose
$g\in G(F)$ carries $x$ into the model Lie lattice. Write $a$ for the
image of $g$ in $G(K)$. A toral representative gives a map $j:T\to G$
which becomes a closed embedding over $K$, a tangent vector $\xi$ on
$T_K$ and an element $m\in G(K)$ taking $x_K$ to $dj(\xi)$.
By `adjoint_naturality`, extending $g\cdot x$ gives $a\cdot x_K$. Hence
$$
  (ma^{-1})\cdot(g\cdot x)_K=m\cdot x_K=dj(\xi).
$$
The torus splits over $K$ by `isSplitTorus_baseChange_of_isSepClosure`.
Thus `HasToralRepresentative.integral` can apply the assumed
[`ToralIntegralStatement`](ToralIntegral.md) to the lattice element
$g\cdot x$ with conjugator $ma^{-1}$. For every character coordinate
$\chi$ this gives
$$
  v_K(X(\chi))=v_K\bigl(d(e\chi)(\xi)\bigr)\geq 0.
$$
Since $X$ represents $b$, `RegularParameter.integral_iff` gives
$b$ integral. Applying the argument to the supplied representatives
at every node and class proves `RegularLieTower.Supported`.

For a closed embedding $i:M\to G$ such as a Levi inclusion,
`HasToralRepresentative.of_levi` explains how one representative for
$y\in\operatorname{Lie}(M)(F)$ gives representatives for the ambient
images of all the chosen rational classes in its geometric orbit.
`GeometricLie.conjugate_point` with identity rational conjugation gives
the required geometric conjugator. The differential of $i\circ j$ is
$di\circ dj$, and the composite is a closed embedding over $K$ by
base change and composition. The tangent vector and its character
coordinates stay the same.

## One reduction measure for all nodes

Fix any family of measures on the nodes. For a reduction Haar measure
$dt$ on $T(F)$, [`ModelNode.induced_iff_normalized`](ModelTowerProof.md)
applies with each given realization. At a node it identifies induction
from $dt$ with the following condition for each class $c$. The measure
on its stabilizer must give the set of elements whose ambient image lies
in $j_c(T(F)_{0+})$ mass `reductionMass e`, where $j_c$ is the specified
centralizer embedding.

A witness to `RegularLieTower.ReductionMeasures` supplies $dt$ and
therefore gives `ModelNode.Normalized` at every node. Conversely, if all
the volume tests hold, `reductionHaar` supplies a single $dt$ on $T(F)$.
Applying the reverse implication at each node with this same $dt$ proves
`ReductionMeasures`. This argument uses neither the toral representatives
nor the toral integrality hypothesis.
