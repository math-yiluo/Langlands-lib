# Integral degree of monodromy classes

Let $m$ be an action on a root datum with cocharacter lattice $Y$ and
weight lattice $X$. Write $C=Y_G$ and $X^G$ for the invariant weights.
`ToralMonodromy.degree` is the map
$$
 C \longrightarrow \operatorname{Hom}_{\mathbb Z}(X^G,\mathbb Z),
 \qquad [y]\longmapsto (x\longmapsto \langle x,y\rangle).
$$
`degree_surjective`, `ker_degree` and `finite_ker_degree` show that it
is surjective with finite kernel exactly $C_{\rm tors}$.

This is an integral lattice calculation. The proof first treats evaluation
on any finitely generated abelian group $M$. Every integral form kills
torsion, and $M/M_{\rm tors}$ is finite free over $\mathbb Z$. To represent
a functional on $M^*$, precompose it with pullback of forms from this
quotient. Reflexivity there gives a class which we lift to $M$. Evaluating
on descended forms verifies that this lift works (`eval_surjective`).
Forms on the quotient separate its points, giving the reverse inclusion
in the kernel calculation (`ker_eval`).

Next `weightFormEquiv` identifies $X^G$ with $C^*$. The transpose relation
in the root datum implies that pairing with a fixed weight descends to
$C$. Conversely, pull back a form from $C$ to $Y$ and represent it by a
unique weight using perfectness. The coinvariant relation makes that
weight invariant. Transporting double dual evaluation along this
isomorphism yields the displayed formula (`degree_project`). The lattice
$Y$ surjects onto $C$, so $C$ is finitely generated and its torsion is
finite.
