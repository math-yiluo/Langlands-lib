# Descent for the mixed standard character

`Langlands.Endoscopy.CoTempered.mixedHeadDescent` proves
[MixedHeadDescentStatement](MixedHeadDescent.md). It constructs the
[comparison](MixedHead.md) by subtracting the diagonal character from the
standard character on each piece of a supported test.

The model is the transfer of the short exact sequence in the proof of
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §7.6, Lemma 7.6.1, pp. 133–134 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The paper uses the Arthur element and a signed diagonal correction. Here
that choice corresponds to $s=0$. The hypotheses `Descent` and
`PrincipalRelations` supply data for every representative $s$. The conclusion
is a comparison on matching tests. The identification of irreducible heads
is a separate step in [MixedHeadProof](MixedHeadProof.md).

## The two decompositions of tests

Write $x,y,z$ for the tempered remainder, mixed parameter and tempered
diagonal parameter. Fix $s$ at $y$ and put $v=U.P.\mathrm{erase}(s)$,
$u=s+s_y$ and $c=U.\mathrm{correct}(s)$, where $s_y$ is the Arthur element.
The new coordinate of $u$ selects the changing side of the ordered split,
negative when that coordinate is nonzero.

For a supported test $f$, `Descent` gives finitely many supported tests
$t_j$ with $\Theta_\pi(f)=\sum_j\Theta_\pi(t_j)$ for every irreducible
$\pi$. Choose a `DescentPiece` for each $t=t_j$. It gives matching tests
$h,k$ at $(y,u),(z,c)$ respectively, with $t$ transported to the group
of $z$ for the second match. It also gives a contracted test $b$ at $x$
with a **pointwise** expansion $b=\sum_i a_i b_i$. Each $b_i$ is supported
at $v$ and has its own matching pair.

In `DescentPiece.base_eq`, linearity on individual characters and exchange
of finite sums give the same expansion for the normalized packet distribution
$D_x(v,b)$. ECR2 at $x$ and `product_eq` express each $D_x(v,b_i)$ as a
product of connected values with the changing factor first. On this side
ECR1 gives the twisted GL trace $T_i$ of the corresponding principal test.
On the opposite side, `stable_cast` transports the connected test along
the equality of keys. ECR1 applied twice to the common principal test gives
the same stable value $S$ as for $h$. Thus

$$
D_x(v,b)=\sum_i a_i T_i S=T S,
$$

where `DescentPiece.trace` supplies the equality $\sum_i a_i T_i=T$ for
the twisted trace of the middle term of the principal sequence.

## Cancellation with the same component index

Let $d$ be the component index of the group of $y$. Write $W_I(v,t)$ and
$W_\Delta(c,t)$ for the occurrence sums weighted by the respective packet
pairings, using the standard and transported diagonal characters. Denote
the ordered endoscopic values by $E_y(u,h)$ and $E_z(c,k)$.

In `DescentPiece.mix_eq`, `Induction.weighted_contract` gives
$d D_x(v+s_x,b)$ for the standard sum. Presentation and temperedness give
$s_x=0$. Applying the assumed `MixedHeadTransferStatement` with
`MixedKernelStatement`, the principal identities and the matching data
in `ProductTests` gives

$$
W_I(v,t)=d T S=d\bigl(E_y(u,h)+E_z(c,k)\bigr).
$$

The Arthur shift preserves support since $\det(s_y)=0$. The map laws give
$\det(c)=\det(s)=\det(u)$, so `support_diag` transports the required support
to $z$, including the coset condition for a full even orthogonal group.
In `DescentPiece.diag_eq`, presentation and temperedness give $s_z=0$.
ECR2 at $z$ and `Spectrum.distribution_shift` then give
$W_\Delta(c,t)=d E_z(c,k)$. The equality of groups identifies the indices.
`Spectrum.realize_single` and `Spectrum.theta_heq` identify each diagonal
character with its transported evaluation.

Subtracting leaves $d E_y(u,h)$. By `weight_sum`, expanding the finite
formal character in each weighted sum carries the original equalities on
irreducible evaluations over to both sums. Summing the differences gives
`Comparison.matchTests` on $f$ without using ECR2 at $y$. The map laws
provide the correction at zero and both determinant equalities. The two
even orthogonal twist comparisons are hypotheses. The construction uses
`U.P.erase`, `U.correct` and `U.generator` directly, so all three required
map equalities hold by reflexivity.
