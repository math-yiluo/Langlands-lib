# Proof of the exterior Whittaker equation in both residual cases

`Langlands.Endoscopy.Tempered.pinnedBranches` proves
[`PinnedBranchesStatement`](PinnedBranchesStatement.md). The hypothesis
on the residual case is a disjunction, and the proof treats its two
alternatives separately. In both, `ExteriorDatum` supplies the even
orthogonal kind, the condition that the shifted component lies outside
the plus subgroup, the component data `ResidualComponent`, the
representative $\delta\notin H$ with $\delta^2=1$, the inclusion
$U\le H$, the preservation of $(U,\chi)$ by $\delta$, the exterior
detector and the bound `Outer.AtMostOne` on every ambient packet member.
Here $H$ is the identity component of the ambient group.

## Positive residual degree

The hypotheses of this alternative, together with the fields of
`ExteriorDatum`, the splitting and the pinned comparisons, are those of
`pinnedExterior`, the proof of `PinnedExteriorStatement`. It gives
`S.ExteriorCell`, the second alternative of the first conclusion. It
records the full cell hypotheses and residual Whittaker dimensions with
total two, and `exteriorCell`, the proof of `ExteriorCellStatement`,
turns it into `P.OuterData`.

## The split zero endpoint

In this alternative the proof establishes `S.Exterior`, the first
alternative of the first conclusion. The second assertion of
`signedPlaceAction`, the proof of `SignedPlaceActionStatement`, turns it
into `P.OuterData`.

**One residual line.** The residual index is `Index.splitEven 0`, so
`TrivialEndpoint` makes the residual group a subsingleton. Every
residual occurrence is irreducible by the label of the residual packet.
For an irreducible representation of a group with one element, the orbit
of a nonzero vector $v$ is $\{v\}$, and it spans the space by
`FiniteIndexRestriction.span_orbit_eq_top`. Thus the space is a line.
Every linear form satisfies the Whittaker equivariance, since the
subgroup element acts trivially and the character value is $1$. The
Whittaker space of each occurrence is therefore the full dual, of
dimension one, which gives `Outer.AtMostOne` on each residual
occurrence. Any linear isomorphism between two such lines intertwines
the trivial actions, so any two residual occurrences carry equivalent
representations. `ResidualCount.distinct` and multiplicity freeness then
show that the two occurrences are equal. The nonempty residual packet
thus has exactly one occurrence $b$, and its Whittaker space is
nontrivial.

**The connected branch.** The connected alternative of
`InducedWhittaker.Branch` also needs a cover of the ambient group by the
two cosets of $H$. In even orthogonal type `ResidualComponent` supplies
a character $\eta$ of the ambient group with $\eta(z)=1$ for $z\in H$
and $\eta(z)=-1$ otherwise. If $x\notin H$, then
$\eta(\delta x)=(-1)(-1)=1$, so $\delta x\in H$. As $\delta^2=1$, this
gives $x=\delta(\delta x)$. The other alternative of
`ResidualComponent` requires a kind other than even orthogonal, which
`ExteriorDatum` excludes. Together with $P\le H$, the connected cell
hypotheses, smoothness for the connected projection and the unique
residual line, this proves `Branch`.

**The exterior equations.** Let $\omega$ be a nonzero inducing
functional on a class $c$. It is a nonzero element of the Whittaker
space of that class, which is therefore nontrivial. The pinned
comparison hypothesis supplies a generic realization, the specified
shifted lift and `PinnedExterior` for the Whittaker space.
`PinnedExterior.equations` converts this into `ExteriorEquations`.
Selecting its two Jacquet values for $\omega$ gives `OuterEquationData`
for the same lift and $\omega$. The remaining fields of `S.Exterior`
come from `ExteriorDatum` and the splitting.
