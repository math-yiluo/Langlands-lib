# Signed regular slices with self-dual centralizer measures

`Langlands.Endoscopy.Generic.SignedDiscriminantSlicesStatement` concerns the
signed fixed group and skew matrix space of `SignedSeparableSlicesStatement`.
The group acts continuously by conjugation with a two-sided Haar measure.
Assume the exponential chart, the nondegenerate product trace pairing $β$
with field trace, a character $ψ$ and `SignedGermData` with distinguished
representative $z$ the opposite shift. The commutator $d_0$ at $z$ comes
with a compact open additive subgroup $L$ whose annihilator under
$ψβ(-,d_0-)$ equals $L+\ker d_0$. Assume the distinguished regular measure
has frame coefficient $dT(L)/db(C^{-1}L)$ for every centralizer frame
and coordinate measure whenever the corresponding `FrameMass` holds.
Here $dT$ is self-dual for $ψ,β$. These are the lattice and measure
conditions of `SignedMeasuredFamilyStatement`.

There are commutator maps $d_y$ extending $d_0$ at $z$ and orbit terms
$N_r$ representing the regular distributions, with $N_{r_0}.x=z$. For
any $v$ with separable matrix characteristic polynomial there is a nonempty
finite row with weight one on each term. It consists of distinct closed
orbits covering exactly the skew points in the ambient conjugacy class of
$i(v)$. Each orbit has centralizer mass one for the self-dual measure on
$\ker d_{X_j}$, where $X_j$ is its representative.

For **every** separated row covering this set with these self-dual masses,
write $δ_j=|\det(d_{X_j}\bmod\ker d_{X_j})|_F^{1/2}$ using the residue
normalized absolute value. Each $δ_j$ is positive. There is an index
$J(r)$ for each regular label, characterized for every $s\in F^\times$
of norm less than one by
$$
N_r.x\in\overline{\{s^{2n}g^{-1}X_j:n\ge0,\ g\in H\}}
\quad\Longleftrightarrow\quad j=J(r).
$$
There are positive $b_r$ with $b_{r_0}=1$ such that **all** complex weights
$w_j δ_j$ give `RegularSlices` with coefficients $w_{J(r)}$ after scaling
the regular distributions by $b_r$. The same $b$ works for every weight
and contraction on this row. No independence across rows is asserted.

This combines the power frames and incidence calculation of
`SignedSeparableSlicesStatement`, `NormalizedIncidentStatement` and
`SquareRayIncidenceStatement` with the mass comparison in
`SeparablePowerMassStatement`. The distinguished lattice condition makes
the positive factor exactly one there. This is a Lie algebra normalization
result and does not assert a transfer identity between groups.
