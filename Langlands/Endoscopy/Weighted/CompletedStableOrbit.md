# Rational vectors in a toral stable orbit over the completed field

Let $F$ be a nonarchimedean local field, $G$ an affine locally finite type group scheme over $F$, and $x\in\mathfrak g(F)$ a Lie element whose full scheme centralizer is a maximal torus. For every separably closed extension $K/F$ and $L$ the completed maximal unramified extension of $F$, `rationalStableOrbit_completed` proves the equality of subsets of $\mathfrak g(F)$

$$
\{y\mid y_K\in G(K)x_K\}=\{y\mid y_L\in G(L)x_L\}.
$$

Here `vectorSection` associates to a Lie vector a section over the identity of $\operatorname{Spec} F$. Its extension to any field agrees with the vector-scheme point of the extended Lie vector by naturality of `Lie.vectorPoints`. The defining property of `Lie.adjointAction` and injectivity of vector coordinates then identify the transporter equations on both descriptions.

For the stabilizer, `vectorFibreIso` identifies a model of the full Lie centralizer with the stabilizer fibre at this section. Indeed, base change along $F\to F$ carries the represented element centralizer to the one represented by the adjoint fibre inclusion, by `Lie.elementCentralizer_isRepresentedBy_fibre`. Uniqueness of the representing object and the identity base change isomorphism give the required identification. This lets us apply `Ngo.Counting.completedOrbit` to the separated vector scheme. Its equivalence of transporter existence, applied to each rational $y$, gives the claimed equality.
