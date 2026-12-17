# Proof of the anisotropic open criterion

`anisotropicOpen` proves `AnisotropicOpenStatement` from
`Langlands.Ngo.Hitchin.AnisotropicOpen`. The argument varies the rational
mark as in the opening of Ngô, *Le lemme fondamental pour les algèbres de
Lie* (Publ. Math. IHÉS 111, 2010), §6.1, p. 104. It uses the finiteness
criterion of §4.10.5, p. 73 and the pointed description of §5.4.7, p. 97
and Corollary 5.5.4, p. 99. The statement assumes simultaneous finiteness
for the full and neutral models and a comparison of each pointed neutral
stalk with the components for the neutral model on the geometric test
curve.

Write $D$ for the original regular base, $r$ for the integral surjection
to $D$ and $p_x$ for the forgetful map from the pointed scheme $P_x$ at a
rational mark $x$. For $y\in P_x$, let $(I,W)$ be the subgroup pair at
its stratum. Write $V(x,y)$ for $M^W=0$ in the integral lattice.

## Finiteness of the neutral stalk

At a geometric point $z$ of $P_x$ with image $y$, `finiteNeutralStalk`
applies the neutral presentation in `componentSheaves` to the identity
étale object and its lift given by $z$. The auxiliary field and subgroup
family for the other parts of that theorem can be taken to be
$\overline{\mathbb Q}$ and the trivial subgroups. The resulting germ map
from $M$ onto the stalk has kernel `neutralRelations` at $(I,W)$. This is
also the kernel of the projection onto the coinvariants $M_W$. Applying
the first isomorphism theorem to both surjections identifies finiteness
of the stalk with finiteness of $M_W$. By `coinvariantFiniteness` this is
equivalent to $V(x,y)$. The computation uses the integral action and
imposes no characteristic condition on the geometric field.

## Lifting through a prescribed point

Let $s$ be a geometric point of $D$ over an algebraically closed field
$K$ and write $|s|$ for its image. For **every** $y\in P_x$ over $|s|$,
we need to compare $V(x,y)$ with finiteness on the test curve at this
particular $s$. The lemma `liftAtPoint` handles one integral or étale
map at a time. In its pullback along the given geometric point, choose a
point projecting to the prescribed point of the source. The projection
of the pullback to $\operatorname{Spec}K$ is again integral or étale.

`rationalPointAt` gives a section of this projection through the chosen
point. In the integral case the pullback has topological Krull dimension
at most zero, so the point is closed. Its residue field inclusion is a
closed immersion. Composing with the integral projection gives an
integral extension of $K$ by a field, hence an isomorphism since $K$ is
algebraically closed. Its inverse supplies the desired section after
composition with the residue field inclusion. In the étale case local
quasi-finiteness makes the pullback locally Artinian over the field. Its
topology is discrete, so `pointOfClosedPoint` gives the section.
Projecting the section to the source yields the lift.

By `pointedAnisotropic` each $p_x$ is étale. Lift $s$ first through
$p_x(y)$ along $r$, then through $y$ along $p_x$. The resulting point
$z$ over $K$ has composite exactly $s$. Applying `NeutralStalkComparison`
to $z$ and using the stalk calculation gives `hAt`, the equivalence

$$
\operatorname{Finite}(\text{components for }J'_0\text{ at }s)
\quad\Longleftrightarrow\quad V(x,y).
$$

## Descent and uniqueness

Let $L\subseteq D$ be the union over $x$ of the images of the loci
$V(x,-)$ under $r\circ p_x$. If $|s|\in L$, any witness gives neutral
finiteness at $s$ by `hAt`. Conversely, surjectivity of $r$ and the
covering assertion of `pointedAnisotropic` give a mark and a point above
$|s|$. Neutral finiteness then gives $V$ at that point. Thus `hL`
characterizes membership in $L$ at every geometric point.

Applying `hL` and `hAt` to the composite of any pointed geometric point
gives the criterion for descent in `pointedAnisotropic`. With the
monotone stratum labels, that theorem gives an open $U$ with underlying
set $L$ and the induced stratifications on precisely the indices with
vanishing invariants. The assumed finiteness comparison transfers `hL`
to the full centralizer $J_0$, proving `IsAnisotropicOpen` for $U$.
Finally, `opens_eq_of_geometric` tests each point of $D$ using an
algebraic closure of its residue field. Every open satisfying the same
geometric criterion therefore equals $U$ and inherits the stated
restriction of each pointed stratification.
