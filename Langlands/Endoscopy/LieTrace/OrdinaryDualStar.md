# Comparing the star actions in ordinary Lie endoscopy

In an `OrdinaryContext` write $\ell:Y_H\to Y_S$ for the given identification
of cocharacter lattices. The two pinned star actions on the common lattice
need not be equal. This module derives their precise relation from the
pinned dual groups and the two splittings of the matrix L-groups.

For root automorphisms $a$ of $S$ and $b$ of $H$, `LiftsStar` requires
$$a^\vee\ell=\ell b^\vee,$$
where the superscript denotes the contravariant coweight map. Equivalently
on weights, the transpose $T$ of $\ell$ satisfies $bT=Ta$. The proof of
`LiftsStar.weight` uses the perfect pairing and the defining formula for
$T$. This determines $a$ uniquely for fixed $b$. The relation respects
multiplication since the coweight maps compose in reverse order on both
sides. When $b$ is a star action, the resulting $a$ fixes every
`IsAdjustedPoint` by the action on the endoscopic torus and rationality
of its splitting.

## The Weyl element

`HasPinnedDualGroups.exists_lift` supplies such an $a$ for every Galois
element $\sigma$, with $b=\sigma_H$ and $a=w\sigma_S$ for some ambient
Weyl element $w$. Let $s$ and $u$ denote the matrices of the ambient and
endoscopic sections at $\sigma$. Their quotient $n=su^{-1}$ belongs to
the ambient complex dual group because both sections project to $\sigma$.
In the common dual torus the action by $n^{-1}$ is the inverse ambient
star action followed by the transported endoscopic star action.
Rationality of the splittings identifies the two Galois actions in the
matrix conjugation identities with the star actions.

The proof of `normalizer_action` lifts $n$ to a point of the pinned
complex dual group. Conjugation preserves its maximal torus in both
directions. The normalizing point therefore induces a Weyl action on
characters. `Cover.exists_mem_weylGroup_coweightEquiv` transports that
Weyl element through the dual root datum, and `inv_conj_torusEmbedding`
identifies its action on torus points. This gives the comparison on the
dual torus in `HasPinnedDualGroups.exists_weyl_action`. Evaluation against
all complex torus points then gives the identity on cocharacters.
No ellipticity condition enters the argument.
