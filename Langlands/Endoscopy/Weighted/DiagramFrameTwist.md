# The neutral centralizer of a torsion point in a matching frame

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.4, in particular p. 152, uses the connected centralizer \(M_\eta\) of the torsion point in forming \(I_\eta = Z_M^\theta M_\eta\). `DiagramFrame.ResidualTwist` records this connected group and the inclusion of the connected fixed torus of the frame as a maximal torus. The rational origin defining the unit acts on the integral model. The base point itself need only be rational with prime-to-residue-characteristic order in the geometric coordinates.

`Joins.ad_torus` computes the action of any joined point on the torus. The first geometric conjugation identifies the two torus embeddings. The torus translation commutes with the torus, so the action is the automorphism `β` specified by the frame.

`Joins.exists_twist` translates the rational origin by a rational Levi point, realizing the action as an algebraic automorphism. The adjoint homomorphism on the semidirect product transfers the torsion equation to this action. Density upgrades the equation on geometric points to equality of automorphisms. `primeToFixed` gives the connected reductive fixed group. The same order bound applies to the restricted automorphism of the torus. Connectedness gives the lift of the fixed torus, and the frame's torus centralizer property gives maximality by `isMaximalTorus_lift`.

`Logarithm.exists_twist` applies this construction to the residual point obtained by removing the rational exponential factor. The construction supplies no integral model of the connected centralizer and requires no integral position for the diagram.
