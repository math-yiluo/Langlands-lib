# Regular lifts and transfer of ordinary orbital germs

`Langlands.Endoscopy.Weighted.OrbitalGerm.orbitalGerm` proves
[`OrbitalGermStatement`](OrbitalGerm.md) for the given orbital families
and their complex linear duals. Write $I_i=A.\mathrm{eval}(i)$, let $K$ be
`vanishing A L`, and write $q:A.Q\to A.Q/K$ for the local quotient.
The local distributions `geometricAt A L` form $K^\perp$.

## Detection and construction

For `denseDetection`, suppose a test $f$ vanishes eventually on the dense
locus $V$. The open basis gives an open $W\in L$ on which $I_i(f)=0$
for $i\in W\cap V$. The zero set is closed by continuity, and density gives
$W\subseteq\overline{W\cap V}$. Thus $f\in K$.

In `exists_germ`, choose a linear section $s$ of $q$ and take
$g=(s\circ q)^*$. Since $s\circ q$ kills $K$, the image of $g$ lies in
$K^\perp$. For each $f$, the difference $s(q(f))-f$ belongs to $K$.
Evaluating it gives $g(I_i)(f)=I_i(f)$ eventually along $L$. The set of
indices on which this equality holds may depend on $f$.

## Lifting in each prescribed neighborhood

Fix **any** germ representative $g$, a detecting set $V$ and $U\in L$.
`IsGerm.map_regularSpan` identifies the image

$$
W=g\bigl(\operatorname{span}\{I_i\mid i\in U\cap V\}\bigr)
$$

with $K^\perp$. The range condition gives $W\subseteq K^\perp$. If $f$
annihilates $W$, intersect $U$ with the set on which the germ identity
holds for $f$. On that intersection, $i\in V$ implies
$I_i(f)=g(I_i)(f)=0$. Detection now puts $f$ in $K$. Thus the common
kernel $W_\perp$ is contained in $K$.

The local test quotient is finite dimensional, so its dual $K^\perp$ and
its subspace $W$ are finite dimensional. The double annihilator theorem
`Subspace.dualCoannihilator_dualAnnihilator_eq` therefore gives
$K^\perp\subseteq (W_\perp)^\perp=W$, even if $A.Q$ is infinite dimensional.
In `regularLift`, membership of a local distribution in this image gives
the required finite linear combination.

## Transfer and a common neighborhood

Write $J_j=B.\mathrm{eval}(j)$ and $K'=$ `vanishing B L'`. For a matching
index $j$, `dualMap_eval` evaluates on a representative of each test class
to obtain

$$
T^*J_j=\sum_{i\in\operatorname{supp}(c_j)}c_j(i)I_i,
$$

where $c_j$ is the matching row. By `RowsNear`, if a subspace contains
$I_i$ eventually along $L$, it contains all terms of this sum for all
sufficiently close matching $j$. It contains the sum as well, including
zero for an empty row. `RowsNear.eventually_mem` gives this implication.

* Apply it to the kernel of evaluation at $f\in K$. Then $J_j(Tf)=0$ for
  nearby matching $j$. Detection by the matching locus gives $Tf\in K'$
  (`RowsNear.transfer_vanishing`). Hence $T^*$ maps $(K')^\perp$ into
  $K^\perp$.
* For an arbitrary $f$, use the subspace defined by $g(\delta)(f)=\delta(f)$.
  The source germ identity puts $I_i$ in this subspace eventually. Combining
  the resulting equality for $T^*J_j$ with the target germ identity at $Tf$
  gives $g(T^*J_j)(f)=J_j(Tf)=(T^*g'(J_j))(f)$ for nearby matching $j$.

Both distributions in the last equality lie in $K^\perp$ by the germ
range conditions and the first application. `eventually_eq_of_geometricAt`
lifts a finite basis of $A.Q/K$ and intersects the sets of agreement for
these lifts. On matching indices in this one set, the two induced forms
on the quotient agree on the basis and hence coincide. `transferGerm`
extends equality from these generators to their span by linearity.
Only the source local quotient needs finite dimension for this step.

## Relation to the ordinary germ argument

The local quotients follow Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.5.1 pp. 119–120 and I.5.4 p. 129.
The image calculation gives the regular lifting of II.2.1–2 pp. 259–262
in the chosen quotient coordinates. The comparison on transferred tests
is the ordinary germ calculation in II.2.6 p. 270 used with these lifts in
II.4.5(3) p. 305. The proof assumes the indicated continuity, finiteness,
matching and detection hypotheses where they occur. Realizing them for
specific orbital families and proving weighted expansions are separate
questions. The source is `moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
