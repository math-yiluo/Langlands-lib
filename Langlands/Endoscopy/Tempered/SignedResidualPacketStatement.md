# The residual packet in a proper tempered induction

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, Appendix D.2, pp. 181–182, uses the generic member of the Levi
packet, then passes to the connected group for the even orthogonal case.
`SignedResidualPacketStatement` is a derived implication that separates the
connected generic member input from the action of a representative on the
full residual representation. The full character identity is ECR2 in §1.6,
p. 22.

Use `PacketTable.ProperInduction` with a presented tempered ambient key.
No self-duality hypothesis is made on the general linear blocks. Assume a
paired, multiplicity-free residual packet and ECR2 on tempered keys of
the same residual group strictly smaller than the ambient group. Fix a
component element $s$ and a group representative $\epsilon$ related by
`ResidualComponent`.

`ResidualSelection` uses a subgroup of the identity component with its
character. Each component has a representative preserving this datum.
Split the full packet representations on restriction, identify the summands
with a family of connected representations, and give their labels by the
full signs on `ConnectedElements`. A selection of this family meets each
restriction. Assume `Generic.SmoothStrong` on the selection, meaning that
there is exactly one generic member there and that its label is trivial.
This allows distinct summands of one restriction to have the same genericity.
When $\epsilon\ne 1$, also assume positive residual degree, injectivity of
the full pairing, and `DetectsOuterGeneric` for the specified component.

The residual key is strictly smaller and tempered with zero Arthur element.
Every general linear block has smaller dimension than the ambient degree
and Arthur dimension one. The label of every full generic occurrence is
trivial on `ConnectedElements`. For even orthogonal groups, or when $s$
belongs to the determinant kernel, one obtains `SignedResidualGeneric`.
In particular, its outer branch counts exactly two generic occurrences.
For **all** representatives the paired action satisfies
$$
\ell\circ\bigl(\langle s,\pi\rangle\,\pi(\epsilon)\bigr)=\ell
$$
on every Whittaker functional of each full residual occurrence. Outside
the even orthogonal case `ConnectedElements` includes every $s$, even
when its dimension parity is nonzero.

The reduction uses `ResidualGenericOrbitsStatement` to propagate the
connected labels, and `OuterGenericFiberStatement` to use the detected
ECR2 value on the other component. The hypotheses leave the existence of
the selected generic packet and the detecting tests as separate inputs.
