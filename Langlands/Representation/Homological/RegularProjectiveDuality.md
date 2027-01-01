# Smooth regular duality on finite projectives

`Langlands.SmoothRep.regularProjectiveDuality.{u,v}` proves
[`RegularProjectiveDualityStatement`](RegularEvaluation.md). Let $G$ be a
locally compact Hausdorff totally disconnected group in `Type u`, and take
smooth complex representations with carriers in `Type (max u v)`. Write
$D$ for [smooth regular Hom](RegularExt.md). If $X$ is projective in this
category and finitely generated over $\mathbb C[G]$, so is $D(X)$, and the
natural map

$$
 e_X:X\longrightarrow D^2(X),\qquad e_X(x)(f)(g)=f(x)(g^{-1})
$$

is an isomorphism. The proof uses compact-open fixed vectors and an explicit
calculation with the two translations on test functions.

## The pairing on a permutation module

For compact open $K$, let $P$ be the
[resized permutation representation](../Jacquet/SmallFixedVectorGenerator.md)
on finitely supported functions on $G/K$. Write $u_K$ for the vector of the
identity coset. The maps `smallFixedVectorLift` and evaluation at $u_K$ are
inverse. In particular `base_ext` tests equality of intertwiners from $P$
on $u_K$ alone.

In `exists_pairing` the [indicator](../Hecke/TestFunction.md) $1_K$ is
fixed by $K$ for both translations. Left invariance gives an intertwiner
$b$ from $P$ to the left regular test functions sending $u_K$ to $1_K$.
Right translation by any $k\in K$ preserves $b$ because it preserves its
value on $u_K$. Thus $b$ is a smooth vector in $D(P)$ fixed by $K$. A
second lift gives $a:P\to D(P)$ with $a(u_K)=b$.

`transpose_pairing` proves $D(a)\circ e_P=a$. Testing the two sides on
$u_K$ and then testing the resulting intertwiners on $u_K$ reduces this to
$1_K(g^{-1})=1_K(g)$. To compute $b$, `pairing_coeff` undoes the resizing
and uses linear induction on a finitely supported function $c$. The basis
vector at $yK$ maps to $x\mapsto 1_K(y^{-1}x)$. Consequently

$$
 a(u_K)(c)(x)=c(xK),\qquad a(c)(u_K)(x^{-1})=c(xK),
$$

where the second identity follows by transposition. This recovers every
coefficient and proves injectivity.

For $f\in D(P)$ the test function $f(u_K)$ is left $K$-invariant. Its
inversion is right $K$-invariant, so $c(xK)=f(u_K)(x^{-1})$ is well defined.
In `finite_coefficients` the support of $c$ lies in the image of a compact
support in the discrete quotient $G/K$, hence is finite. The second formula
and `base_ext` give $a(c)=f$. The smooth category is abelian, so the mono
and epi $a$ is invertible. Since $D(a)$ is invertible too, the transpose
identity proves invertibility of the specified $e_P$.

## A finite decomposition of the identity

`generator_projective` lifts a map out of $P$ through an epimorphism by
[lifting its fixed vector](../Compact/SurjectivityProof.md) and applying
`map_from_base`. The module $P$ is cyclic over $\mathbb C[G]$ by
`smallFixedVectorGenerator_finite`.

In `decompose`, for every $x\in X$ choose a compact open subgroup $K_x$
inside an open stabilizer using
[`commonCompactOpenBiInvariance`](../Hecke/CommonInvarianceProof.md) with
the empty family. The maps $q_x:P_x\to X$ from the corresponding
permutation modules taking $u_{K_x}$ to $x$ induce a surjection from their
[direct sum](../Category/SmoothCoproducts.md). Projectivity gives a section.
By [finite generation](../Category/FiniteGenerationCoproducts.md),
`finite_decomposition_hom_directSum` expresses the section as a finite sum
of its components $p_x:X\to P_x$ followed by the inclusions. Thus for some
finite $S$,

$$
 \sum_{x\in S}q_x\circ p_x=1_X.
$$

By additivity, $1_{D(X)}=\sum_{x\in S}D(p_x)\circ D(q_x)$. In `dual_sum`
the isomorphisms $P_x\cong D(P_x)$ turn this into a sum of factorizations
through the same $P_x$. In `finite_projective_of_sum`, lifting each term
through an epimorphism and summing proves projectivity. Evaluating the
identity on vectors shows that the images of the maps from $P_x$ sum to
the whole group-algebra module. Each image is finitely generated, so the
finite sum is too.

Finally `isIso_of_sum` constructs the inverse of $e_X$ as

$$
 \sum_{x\in S}q_x\circ e_{P_x}^{-1}\circ D^2(p_x).
$$

Naturality at $p_x$ reduces one composite to the identity decomposition
of $X$. Naturality at $q_x$ reduces the other to its image under the
additive functor $D^2$.
