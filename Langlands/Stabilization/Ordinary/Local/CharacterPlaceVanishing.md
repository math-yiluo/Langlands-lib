# Three-place vanishing in character coordinates

`CharacterPlaceVanishingStatement` is an invariant tensor version of the
arithmetic argument for Lemma 8.1 of Arthur, *A stable trace formula III*,
§8, pp. 118–124, especially (8.2)–(8.7). The idea is to keep the three
identified places separate and record the contributions elsewhere as a
function of the character values there.

Let $E/F$ be a Galois extension of number fields with finite group $G$.
Take a free integral module $D$ with $G$-action. Let $P,Q,U$ be three
full decomposition places with distinct places upstairs and a common
multiplicative module $M$, with the matching squares from $P$ to $Q$ and
$U$. Fix an additive identification of $(M\otimes D)^G$ with $T$. Give
$T$ the topology induced by all characters at $P$. A finite family of
nonzero integral forms on $D$ defines the regular set $A$ in $T$ by
excluding the kernels of the associated characters.

Take a finite set $V$ of finite places of $F$ including the three lower
places. The remaining coordinates $b$ record all character values at
infinity and at any finite set $W$ above $V$ omitting the three chosen
upper places. The target of $b$ is its image on invariant idèle tensors,
with the subspace topology. Its regular set requires nontriviality for
each designated character at each recorded place.

Suppose $e$ on $T$ and $k$ on the image of $b$ are complex valued and
continuous on their respective regular sets. Suppose $e$ is odd under
inversion on $A$. For every rational invariant tensor $a$ with nontrivial
designated character values in $E^\times$, write $x$ for its principal
image. Require
$$
e(x_P)+e(x_Q)+e(x_U)+k(b(x))=0
$$
whenever `outsideValues D V x` is zero, meaning vanishing valuations
above places outside $V$ that do not split completely in $E$. Here
$x_P,x_Q,x_U$ are the projections in the common coordinates. Then $e$
vanishes on $A$.

This formulation uses boundedness in the valuation model and takes the
matching and sum identity as hypotheses. It does not globalize local
tori, identify the characters with roots, or derive the sum from a trace
formula.
