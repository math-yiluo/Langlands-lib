# Weyl discriminants of separated groups of roots

`SeparatedWeylProduct` gives a criterion for factoring the absolute value of a Weyl discriminant after extending scalars. This is a linear algebra step for descent of unit orbital integrals to centralizers, motivated by Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986), §5.

Let $g$ be regular semisimple over $F$ with characteristic polynomial split over $E$ by an embedding $\phi$. For a finite family of matrices $B_i$ of sizes $d_i$ over fields $L_i$ embedded into $E$ by $\psi_i$, suppose that the sizes sum to the size of $g$ and each mapped characteristic polynomial divides that of $g$. If for roots $x,y$ of distinct members of the family the absolute value $v$ on $E$ satisfies $v(1-x/y)=1$, then

$$
 v(\phi(D(g)))=\prod_i v(\psi_i(D(B_i))).
$$

Here $D$ is `weylDiscriminant`.

`weyl_root_enumeration` uses diagonalization and `map_weylDiscriminant_eq_prod_of_conj` to enumerate the roots by distinct units and express the mapped discriminant as the product of $1-x/y$ over ordered pairs of distinct indices. Divisibility gives both separability and splitting for the factor polynomials. It also lets us index their roots by indices of the ambient polynomial. The separation hypothesis rules out a shared root between different factors, since such a root would give $v(0)=1$. This makes the index map injective, and the dimension sum makes it bijective. `offDiag_sigma` reindexes the double product and drops all cross terms by their absolute value. Using the enumeration formula for each $B_i$ proves `separatedWeylProduct`.
