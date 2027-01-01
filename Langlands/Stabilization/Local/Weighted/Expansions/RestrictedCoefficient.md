# Equality of the restricted trace and the horizontal coefficient

`RestrictedCoefficientStatement` is the comparison of the two left sides
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.6, pp. 336–338, especially the argument after (2). Here the
two operators act on restrictions of the model representations. The
weight on the induced representation is still the model chamber weight.
Identifying it with a weight constructed on the smaller group is a
separate comparison.

Let $H$ be a Levi of $G$ and $M$ a Levi of the model $X$, over a
non-archimedean local field of characteristic zero. Assume compatible
compact test restrictions and height inclusions from the model to the
smaller pair. The square of twisted Levi inclusions commutes. The two
restrictions come from untwisting extensions $T,V$ with common quotient
$D$ and common quotient Haar measure $dD$, with both level volume
identities. The image of the center of $M$ has finite index in $D$.
Assume $q_X$ is invariant under the model automorphism and
$q_X(j_M(m))=q_M(m)$ in the model Levi chart.

Use full height lattices $Λ,Γ$ of $M,X$, with coordinates $e,a$.
Assume admissibility of the model character, rational chambers $C$ with
cofinal weights for every tempered pair, a realizing weighted family $J$
and a map $Φ$ satisfying `IsRationalPhi` for $J$. Take `HeightAxes` for
$j:Λ\simeq Δ\times N$, $h:D\to N$ in multiplicative notation, a compact
open level $K$ and probability measures $dq,du,dt$ on the respective
tori for $Δ,N,Λ$, with $dt$ Haar. The second coordinate of $j$ is the
composite of the linear Levi projection with $p:Γ\to N$. On the ambient
height based at the image of the Levi origin, $p$ gives $h\circ q_X$.

The two compatible almost compact restrictions exist. For each tempered
pair $τ$ of $M$ there is a compact picture realizing $J_τ$ by an induced
action $P$ and weight $W$, with admissible restrictions of the actions of
$P$ and $τ$. For every almost compact $f$ on $X$ and representative
$φ$ of $Φf$, the restricted $φ$ represents the restricted class.
At every height $y$ of $H$ its slice has twisted trace equal to

$$
\int \mathrm{phase}(-(j(e(A_M y)))_1,s)\,
 I(\mathrm{join}(s,0))\,dq(s).
$$

Here $A_M$ is the Levi height inclusion. The trace on $H$ uses the
operator $τ(V.t)A_τ$. The distribution $I(t)$ uses the restriction of
$P_t$ to $G$, with operator $P_t(T.t)\,\mathrm{origin}_t\,W_t$,
evaluated on the slice of the restricted $f$ at the projected height
of $y$. Both traces use the respective source Haar measures.

The comparison follows by aligning `ChamberProjectionStatement` and
`RationalSliceStatement`. `ChamberCharacterStatement` moves a smooth
compact character extension from the test to the inducing pair, so the
two sums have identical coefficients. The common inverse volume and
inverse character at the common quotient point then give the displayed
identity without a residual scalar.
