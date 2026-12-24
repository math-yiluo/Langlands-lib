# Detecting the exterior action from connected uniqueness

`ExteriorDetectionStatement` specializes the finite-family assertion of
`Outer.TwistedGenericStatement` to a full packet using irreducibility on
restriction. It supplies both the outer detector and the dimension bound
for the exterior comparison on the inducing or ambient group.

The packet and test conventions come from AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.6 and Remark 1.6.2 on pp. 22–23,
Lemma 2.1.1 and Remark 2.1.2 on p. 34, and Appendix D.2 on
pp. 181–182. The test construction here is a consequence of the
conditional twisted transfer result in `Outer.TwistedGenericProof`.

## Datum and assertion

Let $F$ be a nonarchimedean local field of characteristic zero with
absolute value normalized by the scaling law for additive Haar measure.
Choose a nontrivial continuous additive character $\psi$ and
$\varpi\in F^\times$ of absolute value less than one. Take a table with
field index `none`, right invariant group Haar measure and a tempered
parameter of even orthogonal rank $p+q+1$. `EvenIndex` specifies the
Weil group and discriminant character for $d\in F^\times$. The matrix
realization identifies the full group and the two symplectic endoscopic
groups of ranks $p,q$, with their identity subgroups and matrix
topologies. The component $s$ lies outside the plus subgroup.

Assume the packet is paired, its full members are tempered, its labels
are injective and it has a determinant action including the parity rule
on pairings. Assume multiplicity at most one for admissible irreducibles
of the identity subgroup with the restriction of the matrix Whittaker
datum. No count of generic full packet members is prescribed.

The conclusion `ExteriorDatum` holds with the reflection, unipotent
radical and character transported by the same matrix realization. It
includes `ResidualComponent`, the exterior involution and preservation
conditions, containment of the radical in the identity subgroup,
`DetectsOuterGeneric` for the given transfer and `Outer.AtMostOne` for
every full packet occurrence.

## Transfer hypotheses

The analytic inputs have the precise meanings in
`Outer.TwistedGenericStatement` and `Outer.LocalTestStatement`.
`RealizesMatching` identifies the matching relation at the chosen
embedding with the orbital relation on supported tests. `Geometric`,
`SplitComparison`, `LieTransfer` and `LocalLifts` include the support
conditions, pinned comparison, Fourier transfer and chart laws. In
particular the source Jacobian is $|2|^{-(p+q)}$ and the target
Jacobians are one. `OrdinaryCoefficients` requires one generic member
in each target packet and the corresponding character expansions.
`CompactApproximation` provides compatible Rodier data and local
expansions for tempered source representations with the multiplicity
bound. These are hypotheses on the transfer and its local realizations.
The assertion does not construct them or assume the ambient endoscopic
character relation.
