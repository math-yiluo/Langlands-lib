# The splitting identities for split Sp and odd SO

`Langlands.Endoscopy.SplitBC.SplittingStatement` is the conjunction of ten
propositions about the [matrix models](SplitBC.md). The field targets range
over all characteristic-zero fields and the ranks over all natural numbers,
with rank fixed at one for `RankOneStatement`. The propositions are stated
here without general proofs. The examples at the end of the module check the
rank-one interfaces and two numerical matrices.

## The Borel pair

`FlagStatement` asks for an invertible Gram matrix $Q$, isotropy and
dimension $k$ for the initial coordinate spaces $V_k$ with $0\le k\le n$,
and two descriptions of the upper triangular subgroup. It is the simultaneous
stabilizer of the $V_k$ and consists precisely of products $tu$ with $t$ in
the torus and $u$ in the upper unitriangular subgroup. The reason the first
$n$ steps suffice is that their orthogonal complements supply the opposite
end of the full flag. `TorusStatement` asks for injectivity of the diagonal
parameterization, membership in the group for every parameter and the
vanishing of all off-diagonal entries as a criterion for torus membership
inside the group. In odd dimension the middle entry is forced to be one by
the determinant once the paired entries have product one.

## Root groups and Whittaker restriction

`RootStatement` asks for `RootLaws` for every simple root, injectivity of
$x_i$, and the equations $x_i(a)^t Q x_i(a)=Q$ and $\det x_i(a)=1$.
The laws include $x_i(0)=1$, $x_i(a+c)=x_i(a)x_i(c)$ and membership of each
GL realization in both the classical group and the upper unitriangular group.
For the odd short root the cross term from multiplication is $-ac$, exactly
the mixed term in $-(a+c)^2/2$. `ConjugationStatement` asks for

$$D(t)x_i(a)D(t)^{-1}=x_i(\alpha_i(t)a).$$

Here $D$ is `diagonal`. Conjugation scales each matrix unit by the ratio of
its two diagonal entries. For the short root the two linear terms have
weight $t_n$ and the quadratic term has weight $t_n^2$.

`CoordinateStatement` identifies $c_i(u)$ with $u_{i,i+1}$, asks for
$c_i(uv)=c_i(u)+c_i(v)$ and gives the $(i,i+1)$ entry of $x_j(a)$ as
$\delta_{ij}a$. Only the two diagonal endpoints contribute to the product
entry on $U$. For any `ψ : AddChar F ℂ` with $\psi\ne 1$,
`WhittakerStatement` asks for the value $\psi(\sum_{i=1}^n u_{i,i+1})$ and
for $\chi\circ x_i=\psi\ne 1$ as characters with values in
$\mathbb C^\times$. The composition takes the proof of `RootLaws` needed
to form `rootHom`. This proof is a conclusion of `RootStatement`, so the
conjunction assumes no root-group laws. For $n=0$ there are no simple roots
and no assertion of nontriviality on the trivial group.

## Rank one

`RankOneStatement` places the following formulas over the two indicated
Gram matrices.

| Group | $Q$ | $\alpha(t)$ | $x(a)$ |
|---|---|---|---|
| $\mathrm{Sp}_2$ | $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ | $t^2$ | $\left(\begin{smallmatrix}1&a\\0&1\end{smallmatrix}\right)$ |
| $\mathrm{SO}_3$ | $J_3$ | $t$ | $\left(\begin{smallmatrix}1&a&-a^2/2\\0&1&-a\\0&0&1\end{smallmatrix}\right)$ |

The examples compute both weights by reduction. For $a=3$ over $\mathbb Q$
they expand the matrices entry by entry, enumerate the finite indices and
normalize the rational expressions. In particular the $(1,3)$ entry of the
second matrix is $-9/2$. With `i = 0 : Fin 1` and the corresponding matrix
laws, both compositions with `whittaker` type-check as
`Multiplicative F →* ℂˣ`. The two standard inclusions also type-check in
`ForOddSO 1` and `ForSp 1` respectively.

## Form conventions

`BlockFormStatement` uses `blockIndex` to take the first $n$ indices and
then their antidiagonal partners in the same pair order. For Sp this is a
bijection. The reordered form is $-\texttt{Matrix.J}$ since Mathlib uses
$-I$ in the upper right block. The proposition also identifies membership
of the reordered matrix in `Matrix.symplecticGroup`, the point criterion of
`GroupScheme.Symplectic.mem_range_inclusion_iff`. The scalar sign cancels
from the isometry equation, and inversion of that equation exchanges column
and row conventions since $J^{-1}=-J$. For odd SO the index map is injective
and skips the middle coordinate. The restricted Gram matrix is exactly
`GroupScheme.OrthogonalMatrix.polarMatrix`, which models the even hyperbolic
part. The omitted line has norm one in the symmetric pairing.

`SignedFormStatement` compares the signed antidiagonal $S$ used for the GL
twist with the forms $Q$ of A.3 over $\mathbb C$. It asks for `signedChange`
$C$ invertible with $C^t Q C=S$. In zero-based indices $j<n$ the entries of
$C$ at $j$ and $d-1-j$ are respectively $1$ and $(-1)^j$. The middle odd
entry is $\mathrm i^n$ so its square is $(-1)^n$. This congruence compares
forms only. It asserts no compatibility of pinnings under $C$.

## Standard complex representations

`DualStatement` requires `ForOddSO n` on the inclusion of the symplectic
dual in dimension $2n$ and `ForSp n` on the inclusion of the special
orthogonal dual in dimension $2n+1$. For any abstract group $\Gamma$ and
complex matrix representation $\rho$ in the corresponding dimension the
same predicate must be equivalent to existence of a single invertible $C$
with $C\rho(\gamma)C^{-1}$ in that dual for every $\gamma$. This formulation
allows the invariant pairing of `Parameter.HasParity` to be in any basis.
The underlying linear algebra is the congruence of a nondegenerate complex
alternating or symmetric form to the corresponding standard form. The
original Gram matrix is then $C^t Q C$, and determinant is invariant under
conjugation. This concerns the sign and determinant conditions alone. There
is no boundedness, continuity, semisimplicity or classification assertion.

## Source

AGIKMS, `agikms-2410-13504-v3-pdf`, §1.2 pp. 16–17 (splitting and
Whittaker datum), §1.5 pp. 19–20 (standard dimensions, signs and
determinants), A.3 pp. 140–141 (symplectic and odd special orthogonal
matrices and simple root vectors). PDF SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The coordinate tests and form comparisons are internal consequences of
these conventions and the displayed Library definitions.
