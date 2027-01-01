# Equivalence of direct transfer factors at infinity

`Arch.Weil.lsPointEquivalence` proves
[`LSPointEquivalenceStatement`](ArchEquivalence.md), the direct comparison
of Langlands and Shelstad, *On the definition of transfer factors* (1987),
§4.4, p. 34, with the full multiplier of §1.2(iii). Given compatible
transport $\alpha:H\simeq J$, it compares the quasi-split products at
$(h,g)$ and $(\alpha(h),g)$ and the inner-form relative values at
$(h,g;h',g')$ and $(\alpha(h),g;\alpha(h'),g')$. The ambient arguments
are strongly regular. The two sections are conjugated by $x$ and the
absolute value is common. This includes self-equivalences.

The proof factors the change of datum $D\to E$ through the
[intermediate datum](WeilLSDatum.md) supplied by `Weil.LS.intermediate`.
Transporting the inverse connected multiplier back by $x$ gives $z$ in
the identity component of the centralizer of the first extension. The
intermediate datum $A$ has this same extension and $s_A=z s_D$. The
remaining change from $A$ to $E$ is a central equivalence by $x$.
[`Weil.LS.transfer_data`](WeilLSChoice.md) supplies the fixed transfer
data for $A$.

For the first step, [the connected multiplier comparison](ArchLSMultiplier.md)
constructs torus coordinates and adjusts a quasi-split choice without
changing its product. For an inner form it transfers a witness for the
whole relative value to $A$, keeping its cochain. For the second step,
[`pointEquivalence`](ArchPointComparison.md) transports the endoscopic
arguments and compares the values for $A$ and $E$. Its inner-form conclusion
allows distinct cochains realizing the common geometric twist.
