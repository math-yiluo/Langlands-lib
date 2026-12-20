# Integration over two sets of places

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, pp. 149–150, Definition 16.1 and the local class
sums, and p. 154, Lemma 16.14, formula (16.2.2), motivate this
measure-theoretic step of the ordinary splitting argument.

A `HeightBlock` records a finite set of classes, a measured space for
each class, a complex density and heights indexed by chambers. Here the
ambient Levi space is $a$. The heights are given on all root subsets
for ease of indexing. Only the chamber values enter the integrals. For
the block $B$ the ordinary value is

$$
 \sum_c\int_{X_c} v(-H_c(t)) f_c(t)\,d\nu_c(t),
$$

where $v$ takes the volume of the hull after projection to the relative
space. `faceValue` replaces this volume by the one computed above a
face $Q$, with projection away from the specified Levi space $L$.
`total` takes the product classes, product measures and product density,
but uses the volume for the **sum** of the heights.

`Admissible` asks for s-finite quotient measures, positivity of the
negative heights as an orthogonal set wherever the density is nonzero,
and integrability for each face at its own Levi space, class by class.
For two admissible blocks and a Levi space of a root set,
`total_integrable` proves integrability of every product class term.
`total_split` gives

$$
 \operatorname{total}(B,C)=\sum_{L,K}d(L,K)\,
  B_{L,Q_1(L,K)}\,C_{K,Q_2(L,K)}
$$

for the faces of any one regular displacement. In the proof, a vanishing
density kills both sides pointwise. Else `SplittingFaces.weight_add`
splits the hull. Each surviving summand is integrable as a product
of two integrable face terms times a scalar, since both selected faces
have the stated Levi spaces. Zero determinants yield identically zero
terms. Interchange the finite sums with integration, commute the class
and Levi sums, and integrate each separated product by Fubini.

`ofLie` uses `LieSumData` with its actual left quotient spaces and
measures. The density is the class character times the square-root
discriminant factor times the orbit evaluation of the lattice indicator.
`ofLie_value` pulls those constant factors through the integral and
recovers `LieSumData.value` if the specified unprojected heights give
the original weight at each point. The identification of the heights,
verification of admissibility, and parabolic descent of the face values
to orbital integrals on smaller groups are additional geometric steps.
