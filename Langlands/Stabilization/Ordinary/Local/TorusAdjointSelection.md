# Simultaneous realization of marked local twists

Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2, pp. 100–101,
chooses places and constructs an inner form with a specified maximal torus.
`TorusAdjointSelectionStatement` is a variant of that part of the construction.
It applies to arbitrary prescribed local twists with compatible torus charts
and selects a subset of the given places. The ambient group, the torus in
it and the available full places are inputs.

Let $q:G\to A$ be an adjoint quotient and $i:T\to G$ a maximal torus
over a number field $F$. A Galois extension $E/F$ of degree $d$ splits
$T$, of rank $r$. Let $S$ consist of more than $3d\cdot d^r$ finite
places, each with a unique extension to $E$.

For each $v\in S$, put $L=F_v$. A `MarkedLocalTwist` for $q_L,i_L$
contains the adjoint quotient property for $q_L$, a group $J$ over $L$,
a maximal torus $k:T_L\to J$, a locally constant adjoint cocycle $b$, and
an isomorphism $l:J_{\bar L}\to (G_L)_{\bar L}$ realizing the twist by $b$
in the convention of `IsAdjointTwist`. The chart $l$ carries $k$ to $i_L$
over $\bar L$.

Given such data there are a proper subset $U$ of $S$ of size $3d\ge3$,
a locally constant global adjoint cocycle $a$, a connected reductive group
$H$ with chart $e:H_{\bar F}\to G_{\bar F}$ realizing this twist, and a
maximal torus $j:T\to H$ carried to $i$ by $e$.

* If all the given cocycles are identically one, $H=G$.
* At every finite place outside $U$ and every infinite place, the localized
  cocycle is cohomologically trivial and the local groups are isomorphic.
  If $G$ is quasisplit, $H$ is quasisplit at these places.
* At $v\in U$ there is an $L$-isomorphism $f:H_L\to J$ carrying $j_L$ to
  $k$. For some $z\in A_L(\bar L)$ and all $y\in H_L(\bar L)$ one has
  $l(f(y))=\operatorname{Int}(z)e_v(y)$, where $e_v$ is the completed
  chart with the standard place embeddings.

The construction lifts each marked local twist to the image torus in the
adjoint group. Its rank is bounded by $r$. Selection of equal values on
the globally fixed dual points permits a single global torus cocycle,
which gives both the twist and its marked embedding. Equality of the local
torus classes supplies the isomorphisms with the stated inner comparison.
The assertion concerns the ambient groups and tori. It does not include
the Levi comparison or a construction of the initial set $S$.
