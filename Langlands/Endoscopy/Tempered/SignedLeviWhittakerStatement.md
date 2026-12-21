# Whittaker normalization of the shifted Levi operator

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §1.10 pp. 29–32, defines the pairing through a
character identity on the Levi. Lemma 6.3.1 on pp. 106–107 compares
the general linear twist with the Whittaker normalization. The
following derived implication concerns the inducing representation
in the generic constituent argument on pp. 181–182 of Appendix D.2.

Use a `PacketTable.Presentation` with a nonempty list of self-dual
blocks in its sense and a tempered residual parameter whose Arthur
element is zero. Fix one signed word, a residual occurrence $k$, and
its class $c$. All occurrences above $c$ must have the same pairing.
Repetitions are allowed. Assume `SignedLifts`, involutive automorphisms
on the appearing blocks, and `LeviFactors.ProductIdentity` for the
word. This last hypothesis includes determinant compatibility, transfer
of supported tests, the needed sums of residual matches, and the
product trace formula with the GL factor already evaluated. It does
not prescribe the scalar of the extension on any individual class.

The residual input `SignedResidualGeneric` takes two forms.

* For $\epsilon=1$ the representative lies in the plus subgroup and
  every full occurrence admitting a Whittaker functional has pairing
  trivial on this subgroup.
* For an outer involution in even orthogonal type assume a signed
  packet, a representative outside the plus subgroup, detection by
  matched tests as in `DetectsOuterGeneric`, and exactly two generic
  full occurrences. The sign at the representative is left to the
  comparison.

The character on the inducing subgroup must agree on each coordinate
axis with the specified block or residual character. Use one
Whittaker line per appearing GL label and twists preserving these lines
pointwise. The GL hypotheses are needed only in strictly smaller
degree. The residual ECR2 hypothesis is likewise confined to tempered
parameters of the prescribed smaller residual group.

The conclusions give both strict degree bounds and the scalar
`B.sign p.residual k z.s₀` of the original extension relative to
`U.levi z.toWeyl c`. With the specified shift on the left,
`R.shifted p z.toWeyl z.s₀ ε c` fixes every inducing Whittaker
functional by precomposition. The shift here is chosen for the desired
representative. The product identity may use a different representative
to determine the original extension.

This specialization treats the signed presentations and their fixed
classes. It does not construct product transfer or the GL twists,
prove existence of a generic member, or classify general tempered
induction data.
