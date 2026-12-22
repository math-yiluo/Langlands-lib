# The first endoscopic compact theta map

The source is Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.3.1 (1)–(3) and VIII.3.2, pp. 961–962. The latter refers to
the proof in vol. 1, II.1.13, p. 232. The statement gives the construction and
identities in orbital quotient coordinates. It separates the finite calculation
from the realization of the endoscopic data and their symmetries.

Fix the elliptic relevant Levi datum $M'$. Take `C.Q` to be $I(\tilde G,\omega)$,
`(B H).Q` to be $SI(H)$, and `V` to be $SI_{ac}(M')$, using fixed Haar frames.
The ordinary row `base` is the projection of compact theta to that last space.
`EndoscopicFamily` lists the elliptic terms of (1) by `Param`. The omitted
nonelliptic terms have weight zero. `groupAt` selects $H=G'(\tilde s)$ in the
stable subtraction system, `pair` supplies the data for `Coefficient.iLevi`,
and `transfer` realizes the matching rows on the strongly regular set. The
rows there determine a stable class. The construction takes the parameter
list, its identification with the groups and the normalized matching rows as
inputs. It does not classify the elliptic data or construct transfer factors.

For `theta`, stability of subtraction at the listed nodes ensures that an
arbitrary lift of each transfer gives the same answer. For the quasi-split
inner case $M'=M$, `principal` instead adds the ordinary-input subtraction at
$G$ to the proper terms. `PrincipalStatement` identifies this sum with
$p_{M}^{st}\circ{}^c\theta_M^G$ and transfers the height and fixed-point
identities to it. It requires no stability of the ambient subtraction.

`Multiplier` describes a height action by its effect on orbital evaluations.
In (3) take `b` and `c s` from the same function on the ambient height space,
`d` and `q s` its actions on the source and transfers, and `p` the output
action pulled back via $p_{M'}^G$. Agreement is required on the support of
each matching row, as in VIII.2.1 (1). No containment of the corresponding
height lattices is required. `Covers` expresses compatibility of an ordinary
map with both projection and subtraction, as in the transport of VIII.2.2.

For `Symmetric` take the image of $\mathrm{Aut}(\tilde M,M')$ acting on `V`.
The input from II.1.13 is its permutation of the parameters, preservation of
indices and equivalences of the corresponding groups carrying the transfer
rows to one another. The ordinary equivariance of subtraction is again
expressed by `Covers`. The conclusion in `FamilyStatement` is invariance of
the entire sum for every source class. For the principal map it suffices
that the action fixes the stable projection. The spectral assertion (4) is
outside this statement.
