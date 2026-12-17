# Recovery of paired extensions from weighted twisted traces

`Langlands.Endoscopy.Tempered.extensionDetermination` proves
[`ExtensionDeterminationStatement`](ExtensionDeterminationStatement.md).
For a finite family of pairwise inequivalent irreducible admissible
representations $\pi_a$, the weighted twisted character determines each
extension $A_a$ whose weight $c_a$ is nonzero. The group, the representation
spaces and the finite index type have independent universe levels.

Suppose the families $A$ and $B$ give the same values on the spanning set
$S$. Both weighted characters are complex linear functionals on the
Schwartz–Bruhat space, so `LinearMap.ext_on` gives equality of the two
distributions.

For each $a$, both extensions intertwine $\pi_a$ with $\pi_a\circ\theta$.
Thus $A_a^{-1}B_a$ is an endomorphism of $\pi_a$. By
`Langlands.admissibleSchur_scalarEndomorphism` it is $z_a$ times the identity
for some $z_a\in\mathbb C$. Applying $A_a$ to the resulting identity on each
vector gives $B_a=z_a A_a$ as linear maps.

Write $D_a(f)=\operatorname{tr}(\pi_a(f)A_a)$ for the twisted distribution
with respect to the given Haar measure. By `BaseChange.twistedDistribution_smul`,
the distribution for $B_a$ is $z_a D_a$. The equality of weighted characters
therefore reads

$$
\sum_a c_a D_a = \sum_a (c_a z_a) D_a.
$$

The maps $A_a$ are injective and satisfy the twisting relation. Together with
continuity of $\theta$ and the given positive iterate equal to the identity,
these facts allow `BaseChange.twistedDistribution_linearIndependent_of_iterate`
to give linear independence of the $D_a$. No power condition on the $A_a$
is needed. By `Fintype.linearIndependent_iffₛ`, $c_a=c_a z_a$ for each $a$.
At any index with $c_a\ne 0$ we can cancel $c_a$ and obtain $z_a=1$.
The underlying linear maps then agree, hence so do the representation
equivalences by extensionality. At a zero weight the coefficient equation
is automatic and the theorem makes no assertion about that extension.
