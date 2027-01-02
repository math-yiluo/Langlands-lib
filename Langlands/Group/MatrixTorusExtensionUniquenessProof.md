# Conjugacy of extensions of a torus inclusion

The theorem `Langlands.Group.MatrixTorusExtension.uniqueness` proves
`UniquenessStatement`. The key point is to extend the algebraic rigidity
lemma `Cover.unique` to the two given homomorphisms of matrix groups.

Use `IsChart.model` for each chart and `Model.cover` for the surjective
lattice map with its root and normalizer hypotheses. This supplies models
$A,B$ and a common cover $P$. The reference matrix homomorphism is
`P.matrix`, induced by the algebraic map `P.emb`.

## Comparison with the reference homomorphism

In `Cover.conjugate_matrix`, restrict the codomain of the given homomorphism
$i$ to $H_1$ and use the two point equivalences of the models to obtain
$m:A.G(\mathbb C)\to B.G(\mathbb C)$. Applying the matrix representation of
$B$ recovers $i$ evaluated on the corresponding matrix in $H$. In torus
coordinates the hypothesis on $i$ and the formula `P.points` give the same
matrix. Faithfulness shows that $m$ agrees with `P.emb` on these points.
The coordinates cover every point of the maximal torus of $A$.

By `algebraic_of_torus` from `MatrixTorusExtension.AlgebraicGraph`, $m$
comes from an algebraic homomorphism. Applying `Cover.unique` to it gives
an element $a$ of $A.G(\mathbb C)$ such that

$$m(x)=P.\mathrm{emb}(a x a^{-1})$$

on rational points. Transport back to matrices. The image of $a$ under the
reference embedding gives a single $u\in H_1$ with
$i(h)=u P.\mathrm{matrix}(h)u^{-1}$ for every $h\in H$.

## Comparing the two maps

Apply the same comparison to $k$, giving $v\in H_1$. Substitution and the
group laws yield $i(h)=(uv^{-1})k(h)(uv^{-1})^{-1}$ for all $h$. The
conjugator belongs to $H_1$ because this is a subgroup. The proof uses only
the image and torus conditions on the two homomorphisms, so the continuity
and injectivity hypotheses in `UniquenessStatement` are unused.
