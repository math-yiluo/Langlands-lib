# Galois action on tensor points

Let $K/k$ be a possibly infinite Galois extension, $A$ a commutative
$k$-algebra and $G$ an affine group scheme locally of finite type over
$k$. For $x\in G(K\otimes_k A)$, `TensorActionStatement` asserts that
the map $\sigma\mapsto(\sigma\otimes 1)x$ is locally constant for the
Krull topology and that $x$ belongs to the image of $G(A)$ precisely
when this map is constant with value $x$.

This is a descent lemma for the geometric adeles in Kottwitz, *Stable
trace formula: elliptic singular terms* (1986), §6.2, pp. 381–382.
There $K$ is an algebraic closure of a number field $k$ and $A$ is its
adele ring. Local constancy is needed for continuous Galois cohomology
with discrete coefficients. The action concerns the algebraic factor
alone. The fixed point assertion extends the finite Galois statement in
`GroupScheme.TensorGaloisPoint` to this setting.
