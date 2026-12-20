# From complementary relative spaces to lattice complements

This module derives the lattice hypotheses in the splitting coefficient
comparison of `PairedSplitting` from a real realization. The motivating
determinant is that of Halleck-Dubé, *The weighted fundamental lemma for
non-split groups*, arXiv:2611.26750v1, Lemma 17.18 (pp. 180–181).

Let $P$ be a centre presentation projecting integral relations in $X$
into a rational vector space $W$. Write $D_H$ for the rational span of
the projected lattice $\Lambda_H$. A `CenterPresentation.Realization`
consists of a single injective real linear map
$\mathbb R\otimes_{\mathbb Q}W\to V$ taking the scalar extension of each
$D_H$ onto the relative space for $H$ in the given `LeviSpaces`.

By faithful flatness of the scalar extension and injectivity of the map,
the images reflect inclusion of rational subspaces. A nonzero splitting
determinant at $(L,A,B)$ implies that the relative spaces for $A$ and
$B$ intersect in zero and span that for $L$. The image of the scalar
extension of $D_A\cap D_B$ lies in the zero intersection. The extension
of the rational span of $\Lambda_A+\Lambda_B$ has image containing both
relative spaces. Reflecting these two inclusions gives disjoint lattices
and $D_L\subseteq\operatorname{span}_{\mathbb Q}(\Lambda_A+\Lambda_B)$.

`finite_of_span` turns the latter inclusion into a finite index. Induction
on rational linear combinations clears denominators one element at a
time. Pulling back to $X$ puts the relations of $L$ inside the saturation
of the inverse image of the sum. Since $X$ is finitely generated over
$\mathbb Z$, that saturation has finite index over the inverse image.
The relative index formula for inverse images gives the result for the
projected lattices. `Realization.complements` combines both conclusions.
