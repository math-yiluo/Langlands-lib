# Finiteness of strong stable classes meeting a compact set

`Langlands.Stabilization.Elliptic.strongClassCompactFiniteness` proves
[`StrongClassCompactFinitenessStatement`](StrongClassCompactFiniteness.md).
Write $A=\mathbb A_F$, $K=\bar F$, and $\psi:J_K\simeq G_K$ for the
isomorphism supplied by the inner identification. For compact $C\subset G(A)$
we count the strongly regular elliptic stable classes of $J$ whose images
under $\psi$ are conjugate to points of $C$ over $A\otimes_F K$.

The argument follows the characteristic polynomial step in Kottwitz,
*Stable trace formula: elliptic singular terms*, Math. Ann. **275** (1986),
p. 390, proof of Proposition 8.2, first paragraph of the simply connected
derived group case. Here the tensor product condition gives descent of the
coefficients directly, and conjugacy of maximal tori gives finiteness for
each polynomial. This works for the given reference group $J$ without a
quasi-split hypothesis. The count concerns stable classes only and gives no
bound on the adelic conjugacy classes over a fixed stable class.

## Finitely many characteristic polynomials

Choose a closed embedding $\rho:G\to\mathrm{GL}_n$ over $F$ by
`affineLinearEmbeddingStatement`. Suppose that $x\in C$ and $y\in G(K)$
become conjugate in $G(A\otimes_F K)$. Let $p$ and $q$ be the characteristic
polynomials of $\rho(x)$ and $\rho(y)$ respectively. Functoriality of the
matrix representation and invariance of the characteristic polynomial
under conjugacy give
$$
p_i\otimes 1=1\otimes q_i
\qquad\text{in } A\otimes_F K
$$
for every coefficient index $i$.

In `common_polynomial`, choose an $F$-linear functional $\varphi:A\to F$
with $\varphi(1)=1$. Applying $\varphi\otimes 1$ and identifying
$F\otimes_F K$ with $K$ shows that $q_i$ is the image of $\varphi(p_i)$.
Thus $q$ lifts to a polynomial $r$ over $F$. The two scalar maps from $F$
into the tensor product agree, and $A\to A\otimes_F K$ is injective, so
$r$ also maps to $p$. Its degree is $n$, as seen over $K$.

In `finite_charpolys` the image of $C$ under the map to the $n+1$
coefficients of $p$ is compact by continuity. The principal adeles are
closed and discrete, so this compact set contains only finitely many
diagonal vectors from $F^{n+1}$. These vectors determine all the possible
$r$, hence also all the possible $q$. The continuity and finiteness steps
use `continuous_charpolyCoefficients` and `finite_polynomials_of_coefficients`
from `Langlands.TraceFormula.GeneralLinearEllipticClassFinitenessProof`.

## Representatives in a fixed basis

Use the representation $\sigma=\rho_K\circ\psi$ of $J_K$. In
`simultaneous_representatives` choose one maximal torus $T_0$ of $J_K$.
By `FlagCore.exists_torusDiagonal` with `torusFiniteGaloisSplitting`
there is a single matrix $P\in\mathrm{GL}_n(K)$ in whose basis all
matrices of $T_0(K)$ are diagonal. By `maximalTorusConjugacy`, a point
from any maximal torus has a conjugate in the image of $T_0(K)$.

Each `StrongClass` has a representative from a maximal torus of $J$ over
$F$. The torus remains maximal over $K$ by `maximalTorusBaseChange`.
Thus `diagonal_representatives` gives a representative $u\in J(K)$
with
$$
\rho(\psi(u))=P\,\operatorname{diag}(d)\,P^{-1}.
$$
Here `matrix_projection` identifies the matrix of a rational point of a
base change with the affine matrix of its projected point, using naturality
of the point matrix and the global sections of $\operatorname{Spec} K$.
`twist_projection` identifies the action of the base-changed isomorphism
on these points with the given action of $\psi$. These comparisons let us
use the same affine matrix in both parts of the proof.

For a class meeting the compact set in the stated sense, $\psi(u)$ lies
in the prescribed geometric class, so its matrix has one of the finitely
many characteristic polynomials above. Each diagonal entry $d_i$ is a
root of that polynomial by the product formula for a diagonal matrix.
In `finite_diagonal` the finite union of these root sets gives finitely
many tuples $d$ and hence finitely many matrices for the fixed $P$.
The map $u\mapsto\rho(\psi(u))$ is injective because $\psi$ is an
isomorphism and the embedding $\rho$ is a monomorphism. The resulting
finite set of points of $J(K)$ therefore represents all the classes in
question. Passing to conjugacy classes and using injectivity of the
subtype projection from `StrongClass` proves the assertion.
