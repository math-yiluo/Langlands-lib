# Approximation of adelic norms

`Langlands.Stabilization.Ordinary.Local.TorusNormClosureStatement` is an
approximation step for Arthur, *A stable trace formula III*, §8, Lemma 8.1,
pp. 118–122, (8.4)–(8.7). It uses the same set of completely split places as
Arthur but works with norms in tensor coordinates.

For a Galois extension $E/F$ of number fields, put $G=\mathrm{Gal}(E/F)$ and
let $D$ be an integral $G$-module. The motivating case is a cocharacter lattice.
`TorusNorm.adelic` is $J_E\otimes D$, with diagonal action on the tensor of the
idèles and $D$ over the integers. `TorusNorm.principal` is the map from
$(E^\times\otimes D)^G$ to $(J_E\otimes D)^G$ induced by the principal embedding.
We write $N$ for the sum of the $G$-actions.

Choose finite sets of finite places $V$ of $F$ and $S$ of $E$. The condition
`TorusNorm.away V S` on an idèle $x$ asks for the following two properties.

* It equals one at infinity and at each place in $S$.
* At a place outside $S$ above a place outside $V$ that does not split
  completely, it belongs to the local integral unit group.

Let $L:(J_E\otimes D)^G\to X$ be an additive map to a topological abelian group.
For every $d\in D$ suppose $x\mapsto L(N(x\otimes d))$ is continuous and kills
every idèle satisfying `away`. Then for every $y\in J_E\otimes D$, the element
$L(Ny)$ belongs to the closure of the image of the invariant principal tensors
under $L$.

In the local application $S$ consists of the places over $V$. One can include
in $X$ discrete coordinates recording classes modulo compact subgroups at
the nonsplit places away from $V$, in addition to localization at the chosen
places. An open condition of vanishing in the discrete coordinates then
preserves boundedness in taking the closure. The statement allows general $L$
and assumes the two properties above explicitly. It does not construct the
localization of a given torus. The arithmetic input for the implication is
`BoundedApproximationStatement`, applied after adding the exceptional places
of a single idèle to $S$.
