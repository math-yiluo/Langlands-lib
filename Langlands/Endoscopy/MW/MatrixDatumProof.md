# Pinned coordinates and the reference class

`matrixDatum` proves `MatrixDatumStatement` for a fixed matrix chart. It compares the conjugation equation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.5, pp. 8–9, with the semidirect product equation.

Write $R$ for the faithful representation, $T$ for the matrix of the twist and $\sigma$ for the Weil action in the chart. The homomorphism $(g,w)\mapsto(R(g)\sigma(w),w)$ is injective because it is the chart equivalence followed by subgroup inclusion. The extension of the twist acts on $g$ by the dual automorphism and fixes $w$. Since $T$ commutes with $\sigma(w)$, applying the homomorphism turns this action into conjugation by $(T,1)$. The extra conjugation by $(s,1)$ therefore gives the matrix $R(s)T$. Multiplication by the central cocycle goes to multiplication by its matrix, proving both directions of `conj_iff`.

For a datum $D$, membership of $D.s\,T^{-1}$ in the matrix dual group gives a preimage $s$. Right cancellation and faithfulness make it unique. The cocycle comparison in `MatrixCentreProof` recovers a unique pinned cocycle $c$ from `D.cocycle` and identifies its class with the reference class by `D.cohomologous`. Applying `conj_iff` on `D.group` gives the last condition of `Describes`.

For equal reference classes, transitivity of class equality gives the required cohomology proof for the new representative. In each direction the change of reference keeps all three data fields. The inverse laws follow by decomposing the datum and using proof irrelevance. The formula for `IsEquivalence` uses only the two subgroups, the two twisted elements and the fixed matrix model, so it has the same truth value for each given witness.
