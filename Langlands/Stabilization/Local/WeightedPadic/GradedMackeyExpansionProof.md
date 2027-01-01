# Twisted Jacquet traces on the fixed cells

`TraceImage.Graded.Cells.expansion` proves `Cells.Expansion` from
`GradedMackeyCells`. It works in the given compact model and uses the
representative prescribed for each fixed cell. The proof splits the Jacquet
space as a vector space in a way that respects **every open union of cells**.
This lets us compute the diagonal terms even when the twist changes the order
of the cells.

## Open neighborhoods and the permutation of cells

Write $G=M.G(F)$ for the ambient group of rational points, $P$ for the
parabolic of $D$, $Q$ for that of $C$, and $U$ for the radical of $Q$.
Let $d:G\to I=P\backslash G/Q$ be the projection. A set of cells is open
when its inverse image in $G$ is open. The represented geometric lemma gives
finiteness of $I$. The closed subgroup orbit ordering gives a linear order
whose strict and weak initial segments are open (`orderCells`). The smallest
open neighborhood $N_i$ of $i$ exists by finiteness and lies in $I_{\le i}$.
In Lean this neighborhood is `tiny`.

The chart identities on the Levi and the radical show that
$x\mapsto z_D\alpha(x)z_C^{-1}$ takes each double coset into one double
coset. This homeomorphism induces a surjection on $I$, hence a permutation
$\theta$ (`turn`). Its fixed points are precisely `Fixed C D`. The proof
of `turnTiny` uses the homeomorphism on $G$ and injectivity of $\theta$ to
show that $\theta N_i=N_{\theta i}$. If $i\in N_{\theta i}$ then
$N_i\subseteq N_{\theta i}$, so equality follows from cardinalities.
The open initial segments distinguish any two distinct indices. Thus
$i\notin N_{\theta i}$ whenever $\theta i\ne i$ (`moved`).

## Restriction and splitting on coinvariants

Use the equivalence in `Model` to evaluate $v\in V$ as a function on $G$.
For an open set $s$ of cells, let $V_s$ be the $Q$-subrepresentation of
functions vanishing outside $d^{-1}s$. Write $q:V\to W=V_U$ for the
Jacquet quotient map and $H_s=q(V_s)$ for the image in the actual quotient.
Choose $x_i$ over each $i$, extending the given representatives. For
$i\in s\subseteq I_{\le i}$, restriction to $x_iQ$ gives a surjective
$Q$-map
$$R_s:V_s\longrightarrow \mathrm{Sections}(C,D,x_i,\pi),\qquad
(R_s v)(a)=v(x_i a).$$
Its kernel is $V_{s\cap I_{<i}}$. Indeed, the two opens in the left quotient
associated to $s$ and $s\cap I_{<i}$ differ by exactly that orbit. The
proof applies `Geometric.OpenOrbitSupportPair.restriction` with the inverse
representative, as required by its orbit convention (`pair`, `restrictSection`).

Let $q_i$ be the quotient map for the radical inside $Q$ on these sections,
and $Y_i$ its codomain. On $H_{I_{\le i}}$ the rule $qv\mapsto q_iR_{I_{\le i}}v$
is well defined. A radical relation in the ambient representation lying in
the support subrepresentation is already a relation there, by smoothness and
the compact subgroup exhaustion of the radical (`descendRestriction`).
Extend the rule linearly to $r_i:W\to Y_i$. On $H_s$ it still sends
$qv$ to $q_iR_sv$ by evaluation. A relation downstairs lifts to a relation
upstairs by surjectivity of $R_s$. Subtracting the lift gives a representative
in the kernel of $R_s$ (`liftRelation`, `coordinates`). Consequently
$$\ker(r_i|_{H_s})=H_{s\cap I_{<i}}.$$
A linear section of $q_iR_{N_i}$ followed by $q$ gives a lift $j_i:Y_i\to W$
with $r_i j_i=1$. Its image lies in $H_t$ for every open $t$ containing $i$.

`splitSupports` eliminates indices from greatest to least. Starting with the
identity on $W$, let $P_s$ denote the residual operator for the remaining
prefix $s$. It acts as the identity on $H_s$ and maps every $H_t$ into
$H_{s\cap t}$ for open $t$. For $i=\max s$ put $p_i=r_iP_s$ and subtract
$j_ip_i$ from $P_s$. When $i\notin t$, $p_i$ vanishes on $H_t$ since
$s\cap t\subseteq I_{<i}$. When $i\in t$, the lift stays in $H_{s\cap t}$,
and the kernel calculation puts the difference in $H_{(s\setminus\{i\})\cap t}$.
The difference fixes $H_{s\setminus\{i\}}$. This proves the induction and gives
$$\sum_i j_i p_i=1,\qquad p_i|_{H_{I_{\le i}}}=r_i|_{H_{I_{\le i}}},\qquad
p_i(H_t)=0\quad (t\text{ open},\ i\notin t).$$

## Normalization and trace

The compact model embeds in ordinary normalized smooth induction by forgetting
compact support modulo $P$. Finite length follows from `leviInductionFiniteLength`
and injectivity. The pointwise identity in `Model` implies the twisted
intertwining law for $B$ by evaluation and right translation. Applying
`Separation.sourceJacquetAction` gives the admissible normalized Levi action
$\sigma$ on $W$ and the normalized twist
$$b(qv)=\operatorname{root}_C(1)^{-1}q(\rho(z_C)Bv).$$
Every $H_s$ is stable under $\sigma$. The evaluation law at
$z_D\alpha(x)z_C^{-1}$ shows that $\rho(z_C)B$ sends support in $s$ into
$\theta s$. Thus $b$ sends $H_{N_i}$ into $H_{N_{\theta i}}$.

For fixed $i$, both $N_i$ and $N_i\setminus\{i\}=N_i\cap I_{<i}$ are
stable. Hence $\rho(z_C)B$ induces an operator $T$ through $R_{N_i}$ on
sections. To check `AtOrigin`, write
$x_i a z_C=\iota_D(m)u z_D\alpha(x_i a')$ as in that predicate. Left
covariance contributes the half modulus
$\operatorname{root}_D(m)/\operatorname{root}_D(1)$ and the action of $m$.
The half modulus calculation follows the argument in `InducedSections`.
It compares the Haar scaling of the chart at $m$ and at $1$, then uses
unimodularity on the radical and the Levi projection (`rootRatio`,
`halfOnParabolic`, `ev_left`). The origin law contributes
$\omega(x_i a')\operatorname{root}_D(1)$ and $A$. Multiplying gives exactly
the factor $\omega(x_i a')\operatorname{root}_D(m)$ and the operator
$\pi(m)A$ in `AtOrigin`.

On $H_{N_i}$ the projection $p_i$ identifies the quotient by
$H_{N_i\cap I_{<i}}$ with $Y_i$. The Levi action and $b$ descend along
this projection. Admissibility passes first to the subrepresentation and
then through the surjective intertwiner (`quotientAction`). Lifting each
section through $R_{N_i}$ verifies the two normalized formulas on $q_i$,
and the twisted intertwining identity descends as well. Compatibility of
integrated actions with the inclusion and the quotient identifies the trace
of $p_i\sigma(f)b j_i$ with the resulting `OrbitTrace` evaluated at $f$
(`twistedBlock`, `fixedTrace`).

For a moved cell, $\sigma(f)b j_i$ lands in $H_{N_{\theta i}}$, which
$p_i$ kills by `moved`. Thus the whole diagonal operator vanishes
(`offDiagonal`). Finally, `FiniteRankEnd.trace_eq_sum_of_resolution` computes
the trace of $\sigma(f)b$ from these diagonal operators. Summing over the
fixed indices gives the required distributional identity for every test
function, including the empty sum when there are no fixed cells.
