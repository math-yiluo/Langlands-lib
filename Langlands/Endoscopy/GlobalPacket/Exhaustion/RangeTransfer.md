# Counted comparison on the three arithmetic branches

`RangeTransferStatement` specializes `CountedAssemblyStatement` and
`DiscreteRangeStatement` to a simple Hecke stage $G$. Assume lower-rank
support, separation and rigidity of the ambient labels, the ordinary
inducing rule at every level containing the base set, and `SiteComparison`
with original display $D_0$. Fix the invariant form, matching system and
its rows at the parameter radii.

`RangeInputs` concerns a family of packets **before** integrating their
actions. It includes `PresentedFamily` with the adjoint comparison,
coverage by levels, local involutions, the archimedean `CompactAt`
conditions and `ResidualInducing` for the ordinary display at every
level containing the base set. There are three further conditions at
levels containing both the base set and the packet's initial set.

* On `Source.Admissible`, require `StableAt` for all Haar data agreeing
  with the prescribed local measures on the initial places. This uses
  the stable coefficients and normalized local character identities.
* On `Source.Proper`, require `LiftedAt` for the proper inducing and
  endoscopic contributions, including emptiness of the copy type.
* On `Source.Absent`, require the global group to be killed by two,
  the indicated order and group factors for active weights, and
  matching representatives whose individual stable rows avoid the
  transferred class. The empty copy type here comes from `PresentedFamily`.

The result gives integrated actions with `CountedConclusion`. They satisfy
`Matched` on $G.D$ and `Assembled` on $D_0$. On the admissible range the
same models realize the adjoint cut and row criterion, counting each
selected occurrence twice in even special orthogonal type when every
simple block degree is even, and once otherwise. The closed parameter
fibre on $D_0$ vanishes off the admissible range.

This is a conditional reduction for Arthur, §1.5, Theorem 1.5.2 and Mok,
arXiv:1206.0882v5, §2.5, Theorem 2.5.2. Identifying the target, embedding,
packets and rows with a given automorphic example remains part of the
input. The local models are required before selection, and the conclusion
keeps the allowed symmetry on the Hecke algebra.
