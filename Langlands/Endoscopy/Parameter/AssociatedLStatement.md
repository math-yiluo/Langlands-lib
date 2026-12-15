# Descent of the associated L-parameter

`Langlands.Endoscopy.Parameter.AssociatedLStatement k W N ν` states existence and uniqueness of a function from `AClass k W N` to `LClass k W N` satisfying `RealizesAssociated ν`. The parameters are either place type, any topological group `W`, a natural dimension `N` and any continuous positive multiplicative norm `ν` on `W`. In the application use the Weil group and normalized absolute value of §1.1 p. 16 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, PDF `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

This assertion makes explicit the validity and representative independence implicit in §1.5 p. 19. For **every** representative $\psi$, its class must map to the class represented by

$$x\longmapsto\psi(x,\mathrm{diag}(t,t^{-1})),\qquad t=\sqrt{\nu(\operatorname{pr}_W x)}.$$

`RealizesAssociated` requires the L-conditions for this exact homomorphism. There is no boundedness conclusion on its Weil image. For instance the projection onto the Arthur factor in dimension two gives the diagonal itself, unbounded when the norm takes a value greater than one.

The mathematical reason for the validity claim is that the Arthur torus acts algebraically, hence by a sum of weight spaces, and commutes with the semisimple Weil action. The diagonal substitution thus gives a product of commuting semisimple matrices, continuous on `W`. On the Deligne subgroup the substitution is the identity matrix in the Arthur factor, preserving polynomiality. The same intertwiner works after substitution, and representatives exhaust the quotient. The construction `associatedClass` in module `Langlands.Endoscopy.Parameter.LocalGL` implements this descent given validity. This file states the full assertion without proving it.
