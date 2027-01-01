# Simultaneous globalization of copies of one marked local form

Let $E/F$ be a Galois extension of number fields of degree $d$ and $P$ a
finite place of $F$ with a unique place above it in $E$. Write $V=F_P$.
Fix an adjoint quotient $q:G\to A$ over $F$ and a maximal torus $i:T\to G$
which splits over $E$. Over $V$, fix a `MarkedLocalTwist` $X$ of this pair
with connected reductive group $J$.

`MarkedTwistCopiesStatement` gives a Galois base extension $K/F$ and a
compositum $L=KE$ with $[L:K]=d$ and $L/K$ Galois. The torus $T_K$ splits
over $L$. There are finite sets $U\subsetneq S$ of finite places of $K$
with $|U|=3d\geq 3$. Each place in $S$ underlies a `FullCompletion` of
$L/K$ which is a copy of $P$ in the sense of `FullCompletion.IsCopy`.
Thus the maps of both completed fields are bijective, and at least one
such place is kept outside $U$.

There is a connected reductive group $H$ over $K$ with a geometric chart
to $G_K$ satisfying the adjoint twist equation for a locally constant
cocycle. Its maximal torus $j:T_K\to H$ is taken by the chart to $i_K$.
If the input cocycle is identically one, the group can be taken equal to
$G_K$. At each finite place outside $U$ and at each infinite place the
conclusion includes `TrivialTwistAt` for the standard place embedding.

For $v\in U$, put $W=K_v$. The isomorphism `copiedGroupIso` compares
base changes to $W$ through $V$ and through $K$ by way of the direct
base change from $F$. `MatchesMarkedTwistCopy` gives an isomorphism
$H_W\to J_W$ over $W$ identifying the marked tori by this comparison.
For some embedding $\bar V\to\bar W$ over $V$, applying the extended
local chart and the comparison on $G$ after this isomorphism agrees on
geometric points with the completed global chart followed by the action
of one element of $A_K(\bar W)$.

This is a derived version of the group and torus construction in Arthur,
*A stable trace formula III*, §7, (7.4) and Lemma 7.2, pp. 98–101. It
starts with a split-over-$E$ marked reference torus and a full place.
The size $3d$ comes from applying `TorusAdjointSelectionStatement` to
sufficiently many copies of the local twist. `MarkedTwistTransportStatement`
identifies those copies with the original marked form. The result does
not assert existence of the reference datum, an Assumption 5.2 assertion,
or the comparison of Levi subgroups.
