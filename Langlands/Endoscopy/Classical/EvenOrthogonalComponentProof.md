# The determinant fibres of the even orthogonal group

`Langlands.Endoscopy.EvenOrthogonal.component_decomposition` proves
[`ComponentStatement`](EvenOrthogonalStatement.md) for every field $F$ of
characteristic zero, $m\ge 0$ and $d\in F^\times$. In the
[rational coordinates](EvenOrthogonal.md) of rank $m+1$ it gives

$$O=SO\sqcup SO\epsilon,\qquad SO\rtimes\mathbb Z^\times\simeq O.$$

These are groups of field points. The two pieces are determinant fibres.
The result makes no claim about topological connectedness or preservation
of a pinning.

The splitting is the one motivated by Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §1.2, pp. 16–17 and §A.3, p. 141
(`agikms-2410-13504-v3-pdf`, `Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Negating $y$ exchanges the middle coordinates $x+ry,x-ry$ when $r^2=d$.
The proof works directly with $x,y$ and needs no choice of $r$.

## Computing the signs

`matrix_det` applies `LinearMap.det_toMatrix'` and `LinearEquiv.coe_det`
to identify the determinant of the coordinate matrix with the field value
of the unit `det m d g`. The matrix of `epsilon` is diagonal with a single
$-1$ in the $y$ position and all other diagonal entries $1$. Its diagonal
product gives `det_epsilon`. The linear reflection is its own inverse,
which gives `epsilon_sq` by extensionality.

To see that the Gram determinant is nonzero, pair a vector in the left
radical with each coordinate vector. In each hyperbolic pair this reads
off the opposite coordinate. In the middle plane it gives $2x$ and
$-2dy$. All coordinates vanish since $2$ and $d$ are nonzero. This also
covers $m=0$, when there are only the middle coordinates.

Let $b$ be the coordinate basis, $G$ its Gram matrix and $M$ the matrix of
an isometry $g$. The basis $gb$ has the same Gram matrix. Applying
`EpsilonHermitianForm.det_gramMatrix_eq` to $b,gb$ with the identity
involution gives

$$\det G=(\det M)^2\det G.$$

`EpsilonHermitianForm.det_gramMatrix_ne_zero` permits cancellation.
Factoring the square equation gives `det_eq_one_or_neg_one`.

## The two fibres and uniqueness of the decomposition

By the kernel definition of `special`, membership is equivalent to matrix
determinant $1$. Since $1\ne-1$, nonmembership is equivalent to determinant
$-1$. For this second fibre `det_neg_one_iff` takes $h=g\epsilon$, which
has determinant $1$, and uses $\epsilon^2=1$ to recover $g=h\epsilon$.
Conversely every such product has determinant $-1$.

These factorizations give preimages under `assemble` with sign $1$ or
$-1$. For uniqueness, `det_assemble` computes the determinant of
$h\,\mathrm{component}(s)$ as the image of $s\in\mathbb Z^\times$ in $F$.
The integer cast is injective in characteristic zero, so equal products
have equal signs. Right cancellation gives equality of the two $SO$
factors. This proves `assemble_bijective` for the specified homomorphism.
Finally `action_neg_one` unfolds the conjugation action on the kernel and
uses $\mathrm{component}(-1)=\epsilon$ to obtain
$h\mapsto\epsilon h\epsilon^{-1}$.
