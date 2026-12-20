# Jacquet multiplicity and nonvanishing on the selected induction

`selectedApplication` proves [SelectedApplicationStatement](SelectedApplication.md).
Write $A$ for the selected standard module, $i:A\hookrightarrow P_2$ for
`M.into`, $R:P_2\to P_1$ for `C.reorder` and $q:A\twoheadrightarrow\pi$
for the quotient supplied by `D.head`. Here $P_2$ and $P_1$ denote the
induced representations. The proof produces a vector $v$ with $R(i(v))\ne 0$
and a complement $S$ to $i(A)$ in $P_2$ with
$$
[A:\pi]=1,\qquad [S:\pi]=0.
$$
It also shows that $\ker q$ contains every proper subrepresentation of $A$
and that each multiplicity of $\pi$ in $P_2$ transfers to $P_1$.

These are the inputs to the image argument in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, §6.4, pp. 111–113,
Lemma 6.4.3(1) (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The theorem assumes `JacquetData`, `Reordering` and matching Jordan–Hölder
factors. The image of the two-step composite is addressed in
[SelectedStandardProof](SelectedStandardProof.md).

## The open cell and the opposite radical

`flags_geometry` extracts two kinds of information from `ReorderingFlags`.
The closed matrix embedding gives second countability of $G$ and identifies
$Q.P$ with the preimage of a closed block parabolic. The opposite radical
$B$ is also closed. Inverse transpose embeds it as a closed subgroup of the
upper unipotent group. The image of each compact subset of $B$ lies in a
compact subgroup there. Pulling that subgroup back along the closed embedding
gives a compact subgroup of $B$ containing the original subset
(`compact_opposite`). This supplies the compact subgroup hypothesis for
Jacquet exactness.

For the integral, `matrix_cell` shows that multiplication on $Q.P\times B$
is an open embedding. In an arbitrarily small block Iwahori subgroup,
factor $k^{-1}=xyz$ into opposite radical, Levi and radical factors. Then
$k=(z^{-1}y^{-1})x^{-1}$ has parabolic and opposite radical factors in the
same subgroup. The trivial intersection and factor closure hypotheses allow
`CellCriteria.isOpenEmbedding_mul_comap` to restrict the cell to the matrix
image of $G$. Transport along the embedding gives the required cell in $G$.

For the flag labels, $t_i<t_j$ and $q_i\le q_j$ imply $b_j\le b_i$. Strict
inequality gives $s_i<s_j$ directly. Equality forces $a_i<a_j$ by the target
order and hence $s_i<s_j$ by the source order. This yields `Lift.OrderedRadicals`.

## Splitting and nonvanishing

`reorder_and_split` expands the fine section by induction in stages, applies
the outer induction of the Levi projection, and transports the result to $A$.
This defines $s:P_2\to A$. The formula for $i$ under expansion and
functoriality carry the splitting in the Levi to $si=1_A$.

In the induced coordinates, the inclusion is a map $j$ that acts pointwise
by the linear map $L$ obtained by evaluating the Levi inclusion at the
identity. This follows from `Refinement.slice_one`. The map $j$ is injective,
and its domain is nonzero since $A$ surjects onto the irreducible $\pi$.
The fine radical lies in the coarse parabolic. Now `flagRepresentatives`
gives a representative of each integration class conjugating back into $B$.
With the open cell and the pointwise formula, `selectedNonvanishing` gives a
section $f$ on which the normalized integral applied to $jf$ is nonzero.
The equivalences and scalar formula of `Reordering` transport this witness to
$R\circ i$. This works even if $P_2$ has a second standard summand.

## Counting the constituent

Let $T$ be the irreducible inducing representation and $J$ the opposite
Jacquet functor from `JacquetData`. In `jacquet_count`, the distinguished
piece of the filtration of $J(P_2)$ contributes one copy of $T$. In the
case $T\oplus U$, product additivity gives $1+0$ because $U$ is irreducible
and inequivalent to $T$. An equivalence from any simple factor in any other
piece to $T$ would identify the two scalar actions on a nonzero vector,
contradicting their different norms. Filtration additivity gives
$[J(P_2):T]=1$.

By second adjointness, the Hom set from the induction of $T$ to $\pi$ is in
bijection with the Hom set from $T$ to $J(\pi)$. The first has at least two
members, zero and the transported surjection $q$. Thus the second contains a
nonzero map, injective by irreducibility of $T$ (`adjoint_subquotient`).

Matching composition series give finite length of $P_2$, and $qs$ exhibits
$\pi$ as a quotient of $P_2$. Applying `SmoothRep.multiplicity_one_of_exactImage`
with `jacquetFunctor_mapsShortExactIntertwiners` gives $[P_2:\pi]=1$.
In `split_count`, take $S=\ker s$. The decomposition
$x=i(sx)+(x-i(sx))$ and $si=1_A$ show that $S$ complements $i(A)$.
Additivity gives $[S:\pi]+[A:\pi]=1$, and the surjection $q$ forces
$[A:\pi]\ge 1$. This proves both counts. For `transfer`, the matching of
composition factors restricts to a bijection on the indices of the copies
of $\pi$. Independence of the composition series then transfers any given
count from $P_2$ to $P_1$.

Finally, the count in $A$ includes a finite composition series. Consequently
its subrepresentation lattice is coatomic. In `largest`, extend any proper
subrepresentation to a maximal proper one. The quotient by it is smooth and
irreducible, so `D.head` identifies its kernel with $\ker q$. This proves
`D.LargestProper`.
