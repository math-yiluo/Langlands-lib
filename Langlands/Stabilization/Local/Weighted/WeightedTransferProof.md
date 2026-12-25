# Proof of the transfer and subtraction laws for weighted expansions

`weightedTransferLaws` proves `WeightedTransferLaws` from the module
`Langlands.Stabilization.Local.Weighted.WeightedTransferStatement`, the
operations on expansions underlying Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.2.4–6, pp. 263–268. The proper terms
are treated as a sum already given for each target; identifying that sum with
a Levi expansion on the source is not part of the statement.

Notation. For an entry $i$ write $T_i$ for its transfer `(E i).transfer` from
`B.Q` to the target quotient, ${}^tT_i$ for its transpose `dualMap`, and $c_i$
for the scalar `endoscopicFactor` attached to the entry and the index $m$.
Then `endoscopicWeighted E m S` is $H_m(S)=\sum_i c_i\,{}^tT_i\circ S_i$ and
`stableWeighted E I S` is $I-H_1(S)$. The source filter $F$ on `Dist A` is
arbitrary. The proof uses only finite intersections of members of $F$, so it
also covers filters that restrict to stable distributions of equisingular
support.

## Support of the transferred top term

The main step is that $H_m(h)\delta$ lies in `supportedOn B p C` for every
$\delta$. Since $C$ is finite, `geometricAt_regularNear` from the module
`Langlands.Stabilization.Local.Weighted.GermsProof` identifies
`supportedOn B p C` with `geometricAt B (regularNear B p C)`, the dual
annihilator of the tests whose regular evaluations vanish near $C$. The same
lemma, applied to the finite set $U_i$, identifies `supportedOn` for the
target with the corresponding annihilator there. Submodules are closed under
finite sums and scalar multiples, so it suffices to show that
${}^tT_i(h_i\delta)$ annihilates every test $f$ vanishing near $C$. For such
$f$, `RowsNear.transfer_vanishing` from the module
`Langlands.Endoscopy.Weighted.OrbitalGermProof` shows that $T_if$ vanishes
near $U_i$; it combines the hypothesis `RowsNear` with the detection
hypothesis `Detects` for the matching regular locus. The target expansion puts
$h_i\delta$ in the target annihilator, so
$({}^tT_i h_i\delta)(f)=(h_i\delta)(T_if)=0$.

## The transferred expansion

Fix a test $f$ on `B.Q`. For each $i$ the target expansion at the test $T_if$
gives a member of $F$ on which $S_i\delta(T_if)=h_i\delta(T_if)+R_i\delta(T_if)$.
The index type is finite, so these finitely many members intersect in a member
of $F$ (`Filter.eventually_all`). On the intersection, expanding
$H_m(S)\delta(f)=\sum_i c_i\,S_i\delta(T_if)$ and distributing the scalars
across the sum gives $H_m(S)\delta(f)=H_m(h)\delta(f)+H_m(R)\delta(f)$. With
the support step this is the expansion of $H_m(S)$ with top term $H_m(h)$ and
proper sum $H_m(R)$, for every $m$. The member of $F$ may depend on $f$, as
`WeightedExpansion` allows.

## Stable subtraction

Let $I$ have the expansion with top term $g$ and proper sum $P$. For each
$\delta$, the value $(g-H_1(h))\delta$ is a difference of two elements of the
submodule `supportedOn B p C`, so it lies there. For a test $f$, intersect the
member of $F$ given by the expansion of $I$ at $f$ with the one given by the
expansion of $H_1(S)$ at $f$; on it

$$(I-H_1(S))\delta(f)=(g-H_1(h))\delta(f)+(P-H_1(R))\delta(f)$$

by rearranging (`abel`). This is the expansion of `stableWeighted E I S` with
top term `stableWeighted E g h` and proper sum `stableWeighted E P R`.

## Independence of representatives and simultaneous vanishing

Equality of germs in `Filter.Germ` is eventual equality (`Filter.Germ.coe_eq`).
`endoscopicWeighted_congr` shows: if $h_i$ and $h'_i$ agree on a member of $F$
for each $i$, then $H_m(h)$ and $H_m(h')$ agree on the intersection of these
finitely many members. This gives equality of the two values of
`endoscopicWeightedGerm`. For `stableWeightedGerm`, intersect in addition the
member of $F$ on which $g$ and $g'$ agree; there $g-H_1(h)$ and $g'-H_1(h')$
agree.

`endoscopicWeighted_vanish` shows in the same way: if each $h_i$ vanishes on a
member of $F$, then $H_m(h)$ vanishes on their intersection, so every value of
`endoscopicWeightedGerm` at $h$ is zero. If moreover $g$ vanishes on a member
of $F$, then $g-H_1(h)$ vanishes on the intersection with the member for
$H_1(h)$, so `stableWeightedGerm E F g h` is zero.

These arguments compare the distributions themselves, not their values on a
fixed test, so the members of $F$ used here do not depend on a test.
