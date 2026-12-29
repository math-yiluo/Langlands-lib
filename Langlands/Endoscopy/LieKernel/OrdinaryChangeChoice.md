# A factor choice after transport

`OrdinaryContext.Diagram.transport_choice` constructs a factor choice on `Diagram.transport` from a choice on the original diagram. Assume connected reductivity of $S,H$ and `C.CarriesRoots`. Supply regular new points with Lie coordinates mapping to the same new target, and new a-data $A'$ on the target torus agreeing on its roots with the new root differentials. The old choice has a-data $A$, point $s_T$ and splitting value $I$. The new choice keeps $s_T$ and has splitting value

\[
 I'=I\,\operatorname{NormSigns.product}(\rho,R_S\setminus R_H,A'/A).
\]

Here $\rho$ acts on the character lattice of the target torus and $R_H$ is the subset `rootFinsetFrom` selected by pullback along the admissible embedding.

To apply `change_by_norm_signs` to this torus, base change its maximality and choose a root datum over the separable closure by `rootDatumExistence`. `galois_pairing_of_maximal` gives the Galois compatibility of the pairing, and `FactorChoice.detect` gives exactly the required coroot test for $s_T$. The resulting splitting witness and the prescribed root differentials supply the new fields of the choice. Its transport equation for $s_T$ is unchanged because the torus maps have been retained.
