# Block factorization of the standard Iwahori

For a standard block parabolic \(P=MU\) in \(\mathrm{GL}_{n+1}(F)\) over a field with a valuative relation, let \(\overline U\) be its opposite unipotent radical. `standardIwahoriBlockFactorization` expresses each element of the standard Iwahori \(I\) as a product of an element of \(I\cap\overline U\), one of \(I\cap M\), and one of \(I\cap U\), in that order.

The residue of an Iwahori element is upper triangular. Lifting its residue entrywise preserves upper triangularity, so the lift lies in \(I\cap P\). Dividing on the right by the lift leaves an element of the first principal congruence subgroup. Its ordered block factorization supplies the opposite radical factor and a parabolic factor. Absorb the residue lift into this parabolic factor. Extracting the block diagonal preserves the Iwahori conditions on the entries of the matrix and its inverse, so the Levi part lies in \(I\) and the remaining upper radical part lies in \(I\) as well.

This factorization supplies the subgroup product in the contraction proof of the Jacquet fixed-vector comparison invoked by Waldspurger, *Sur les germes de Shalika pour les groupes linéaires* (1989), §2.3, p. 205, with reference to Casselman's Theorem 3.3.3.
