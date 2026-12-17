# Passing from inertia and Frobenius to the full group

`frobeniusCoinvariants` proves `FrobeniusCoinvariantsStatement`, the algebraic comparison motivated by Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §1.6, Lemmas 3.9.3–4 and Lemma 8.2.4.

Write $C=M_I$. The map $M\to M_\Gamma$ annihilates inertia differences, and the induced map on $C$ annihilates Frobenius differences. This gives a homomorphism $f:C_{s_C}\to M_\Gamma$. For the reverse map, the projection $M\to C_{s_C}$ is invariant under $I$ and $F$. The lemma `invariant_of_dense_powers` uses induction on the exponent and local constancy of the orbit maps to extend invariance from the dense set of products $F^n i$ to all of $\Gamma$. Thus the projection factors through $M_\Gamma$. Evaluating on representatives proves injectivity of $f$ by a left inverse and surjectivity by lifting each class in $M_\Gamma$ to $M$.

Compose with the isomorphism $P_s\to C_{s_C}$ from `coinvariantExtension`. The formula on representatives determines the result uniquely because $P\to P_s$ and $M\to C$ are surjective. Finally `passing_to_torsion` restricts the isomorphism using `MulEquiv.comap_torsion` and `Submodule.torsion_int`.
