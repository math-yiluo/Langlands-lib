# The dual twist difference on the pullback

`TwistDescentStatement` gives the continuous Weil-equivariant homomorphism $[x,y]\mapsto y/\theta(y)$ on the dual pullback in adapted original torus coordinates. It also asserts that the twist is continuous, commutes with the Weil action and fixes the image of the smaller torus pointwise.

Let $V$ be the original [dual section](AuxiliaryComparison.md), $k$ its embedding of the original torus $C$ into the matrix L-group and $g$ its Weil section. The torus has a group topology and a Weil action by automorphisms. For $s\in C$ and a group automorphism $\theta$ of $C$, `DualSection.Adapted` means that there is a matrix pair $\tau$ with
$$
 (\widetilde s,1)=k(s)\tau,\qquad \tau k(y)=k(\theta(y))\tau,\qquad \tau g(w)=g(w)\tau.
$$
Here $\widetilde s$ is the twisted element of the endoscopic datum. These conditions describe the coordinates in which the original torus section is fixed by the representative of the twist. No existence assertion for these coordinates is made.

In any [dual pullback](DualDescent.md) whose second embedding is $V.R.\iota$, `DualPullback.IsDifference` prescribes the map on representatives. Its uniqueness is among group homomorphisms. The factorization through the quotient depends on pointwise fixation of $V.R.\iota$, which follows from the endoscopic conjugation equation on elements over the identity. The auxiliary coordinate makes no contribution to this map.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.1 (2.1.4a) and §4.4 pp. 41–45, especially (4.4.1) and (4.4.2). The statement isolates the map on the left of (4.4.2) and derives its descent and continuity in matrix coordinates.
