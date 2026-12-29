# Decomposing a nonarchimedean Arthur parameter for GL

`Langlands.Endoscopy.Parameter.arthurDecomposition` proves
`ArthurDecompositionStatement`. Write $L=W_E\times D$, with $D$ the Deligne
$\mathrm{SL}_2(\mathbb C)$, and write $H$ for the Arthur $\mathrm{SL}_2(\mathbb C)$.
For a positive integer $b$, let $S_b$ be the symmetric power of degree $b-1$ in
the coordinates of `GlobalGL.arthurHom b`.

The proof first splits the representation of the **full product** $L\times H$.
By `completeReducibility` it is semisimple. In `summands`, the module over
the complex group algebra is therefore an internal direct sum of simple
submodules. Finite dimensionality over $\mathbb C$ makes the module Noetherian
over the group algebra, so this independent family is finite. Transporting
the submodules to subrepresentations gives an internal sum of irreducible
representations. In rank zero the family is empty, since a simple module
contains a nonzero vector.

## Passing the parameter conditions to a subspace

`sub_parameter` uses an injective linear map $J$ intertwining a representation
$\rho$ of $W_E\times\mathrm{SL}_2(\mathbb C)$ with a tempered L-parameter $\tau$.
Choose a linear left inverse $P$ of $J$. The matrix of $\rho(z)$ is
$P\tau(z)J$. Each Weil operator is semisimple by restricting the corresponding
operator of $\tau$ to the invariant range of $J$ and identifying this range
with the domain of $J$.

The continuous map $Q(M)=PMJ$ recovers the Weil matrices and, by evaluation
at inverse group elements, their inverses. This gives continuity into the
group of units and preserves relative compactness by
`MixedBlockShape.boundedOnWeil_of_continuous`. On the special linear factor,
the entries of $P\tau(z)J$ are fixed linear combinations of polynomial
entries, giving the required algebraicity.

## Finding a symmetric power

Fix a simple summand $V$ with action $T$. After interchanging $D$ and $H$
and restricting to $W_E\times H$, apply `sub_parameter` to the inclusion of
$V$ in coordinates. This gives a positive-rank L-parameter $\chi$ whose
special linear action is the action of $H$ on $V$.

`exists_symmetric` finds a copy of some $S_b$ in that action. Use
`BlockDecomposition.exists_decomposition` for $\chi$. For an Artin block
with Weil rank $a$ and symmetric power degree $m$, `ArtinBlock.trace`
at $(1,h)$ gives

$$a\,\operatorname{tr} S_{m+1}(h^{-1})
  =a\,\operatorname{tr} S_{m+1}(h).$$

The Weil trace at the identity is $a$, the norm factor is one, and
`BlockLift.symChar_inv` gives the equality. This is the trace of
$I_a\otimes S_{m+1}(h)$, realized by `copies` with trivial Weil action.
Summing over the blocks gives equality of characters on $W_E\times H$
between their direct sum and $(w,h)\mapsto\chi(1,h)$. Both are L-parameters,
so `completeReducibility` and `StandardParameter.class_eq_of_character_eq`
give a simultaneous conjugacy. A coordinate of the nonzero total space
selects a block and a multiplicity index in that block. The coordinate
injection `include_copy` followed by the conjugating matrix embeds the
corresponding $S_b$ into the restriction to $H$.

## Recovering the tempered factor

Inflate $S_b$ to a representation $\kappa$ of $L\times H$ by projection to
$H$. The embedding just obtained gives a nonzero intertwiner on the normal
subgroup $H$. In `factor`, `Clifford.exists_irreducible_tensor_intertwining`
then gives an irreducible representation $\xi$ of $L\times H$, trivial on
$H$, and a nonzero intertwiner

$$f:\kappa\otimes\xi\longrightarrow V.$$

By `MixedBlockShape.arthur_irreducible`, $\kappa$ stays irreducible on $H$.
Thus `BushnellKutzko.isIrreducible_tensor_of_irreducible_restriction` makes
the source irreducible. Since $V$ is irreducible too, $f$ is an isomorphism.
The restriction $\rho$ of $\xi$ to $L$ has the same image as $\xi$, hence
is irreducible and has positive dimension $e$.

For the first coordinate vector $u$ of $\mathbb C^b$, the map
$y\mapsto f(u\otimes y)$ embeds $\rho$ into $V$ as an $L$-representation.
Projection to the first coordinate on the left tensor factor splits
$y\mapsto u\otimes y$. Composing the embedding with $V\hookrightarrow\mathbb C^N$
and applying `sub_parameter` to the original restriction to $L$ yields
a tempered L-parameter $\phi$ with exactly the operators of $\rho$.
Consequently each subspace stable under all $\phi(z)$ is zero or the whole
space.

## One choice of coordinates

`tensor_basis` transports the tensor product basis along $f$ and indexes it
by the multiplicity coordinate first. In this order the entry at
$((i,r),(j,s))$ is $\phi(z)_{ij}S_b(h)_{rs}$, as in `temperedArthurBlock`.
Collect these bases across the internal direct sum. Every operator preserves
each summand, so its matrix in this basis is block diagonal. `changeBasis`
identifies the disjoint union of the basis indices with $\mathrm{Fin}(N)$
by an equivalence $\sigma$. If $g$ sends standard coordinates to the
reindexed basis coordinates, the change of basis formula gives
$g\psi(t)=M(t)g$ for every $t$, with $M(t)$ the reindexed block diagonal
matrix. Both $\sigma$ and $g$ depend only on the chosen basis.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.5 (p. 20) and §3.1 (p. 63), use the form $\phi\boxtimes S_b$ for the
good-parity decomposition and for an individual block, respectively.
The argument here derives the general linear group decomposition from
the Library's results on complete reducibility, Artin blocks and tensor
products. It uses no parity hypothesis.
