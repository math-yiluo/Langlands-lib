# Actions on characteristic subgroups and quotients

`QuotientAutAction` pairs an action on a group-scheme quotient with the
equivariance square for the quotient map. For a quasi-compact fppf quotient,
each source automorphism preserving the full kernel descends by fpqc
homomorphism descent. Uniqueness after precomposition with the quotient
projection gives the action laws. In particular, if the kernel represents
the unipotent radical of a field group, its maximality among smooth
connected normal unipotent subgroups gives the required preservation.

`IsClosedSubgroup.exists_restrictedAction` obtains the action on a
closed subgroup whose represented range is stable on all tests. It factors
each automorphism along the subgroup inclusion, and monicity gives the
action laws. `exists_equivariant_largestCentralSplitTorus` applies this
to the largest central split torus of an affine field group of finite type.
Every automorphism takes its inclusion to a central split torus inclusion.
The universal property of the largest such torus gives the factorization.

These are the quotient and central-torus equivariance steps in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), in the proof
of Proposition 12.2.4, printed pp. 442–443 (PDF pp. 473–474).

- Source `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
