# Normalizing the outer test combination

`Langlands.Endoscopy.Tempered.outerRemoval` proves
[`OuterRemovalStatement`](OuterRemovalStatement.md). The trace calculation
is `Langlands.Endoscopy.Tempered.pinnedTrace`, the proof of
[`PinnedTraceStatement`](PinnedTraceStatement.md).

## Notation

Fix a `TablePlace` $P$ satisfying `TablePlace.OuterData`, and write
$s=p(z)+s_\psi$. Unpacking the hypothesis gives the even orthogonal kind,
occurrence data $N$ with a splitting $S$ of every induction, the element
$\epsilon$, the pair $(U,\chi)$, the detecting combination
$(b_t,f_t,h_t)_{t<n}$ of `DetectsOuterGeneric`, the multiplicity bound, the
functional identity and the dimension count. The proof does not use
$s\notin$ plus, $\epsilon\notin G^\circ$ or $\epsilon^2=1$.

For an occurrence $j$ of the residual packet let $c_j$ be its class, $I_c$
the induction from the class $c$ and $T_c$ the paired self-map of the word
$z$ on $I_c$. Write $W(V)$ for the space of $(U,\chi)$-equivariant
functionals on $V$. By `Operators.value`, the operator value is
$$
R(f)=[G:G^\circ]^{-1}\sum_{j}\operatorname{tr}\bigl(T_{c_j}I_{c_j}(f)\bigr),
$$
the sum running over residual **occurrences**, so a class occurring
several times contributes several equal terms. The even orthogonal kind
has index $2$, so the full index factor is $1/2$.

## One residual occurrence

`OuterRemoval.split` turns $S(c)$ into a `Splitting` of $I_c$. Its index
set is the set of marked summands `N.Summand c`. The summand $k$ is the
model of the label `N.label c k`, admissible and irreducible by the data
carried with the label, and the inclusions, projections and their
relations are those of $S(c)$.

For a residual occurrence $j$ and a summand $k$ of $c_j$, take the full
packet occurrence `N.matchOcc ⟨j,k⟩`. The equality `N.preserves`
identifies its label with the summand label, so the multiplicity bound
and the scalar of the detecting combination on this packet occurrence
apply to the summand $k$. `pinnedTrace`, with the Haar measure of the
group that defines the packet characters and the functional identity
for $c_j$, then gives
$$
\sum_t b_t\operatorname{tr}\bigl(T_{c_j}I_{c_j}(f_t)\bigr)
 =\dim W(I_{c_j}).
$$

## The index factor

`OuterRemoval.normalized_sum` interchanges the sums over $t$ and over the
residual occurrences. By the dimension count of `OuterData`,
$\sum_j\dim W(I_{c_j})=2$, which cancels the index factor:
$$
\sum_t b_t R(f_t)=\tfrac12\sum_j\dim W(I_{c_j})=1 .
$$
This is `OuterRemoval.evaluate`.

## The two conclusions

If every $R(f_t)$ vanished the last sum would be zero, so some
$R(f_t)\neq0$. The test $f_t$ is supported and matches $h_t$, which gives
the first conclusion.

Let $e$ satisfy $E(h)=e\,R(f)$ for every supported test $f$ and every
matching $h$. Then
$$
e=e\sum_t b_t R(f_t)=\sum_t b_t E(h_t)=1,
$$
the last equality being the normalization in `DetectsOuterGeneric`.
Substituting $e=1$ into the assumed proportionality gives
$E(h)=R(f)$ on every supported match, which is
`InducedLabels.Supported`.
