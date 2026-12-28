# Comparison under a product isogeny

The compact torus orders entering the central covering calculation of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, involve both finite torsion and free parts of the inertia coinvariants. This module isolates the ratio that is multiplicative under isogeny.

Let \(X,Y,Z\) be finitely generated abelian groups with \(\Gamma\)-actions. A `ProductIsogeny` consists of equivariant maps \(X\to Y\times Z\) and \(Y\times Z\to X\) whose two composites are multiplication by the same positive integer \(n\). For a normal subgroup \(I\) and \(\phi\in\Gamma\), put \(D_X=\phi-q\) on the coinvariants \(X_I\), and similarly for \(Y,Z\).

The forward map descends by the universal property of coinvariants. For the reverse map one descends each summand and adds. On the images of lattice elements, the two composites again act by \(n\). Thus the kernel and cokernel of the forward map on coinvariants are killed by \(n\), hence finite by finite generation. The forward map intertwines \(D_X\) with \(D_Y\times D_Z\) by equivariance.

`ProductIsogeny.ratio` applies `linearRatio_square` and `linearRatio_prod` to prove

\[
 \frac{|\ker D_X|}{|\operatorname{coker}D_X|}
 =
 \frac{|\ker D_Y|}{|\operatorname{coker}D_Y|}
 \frac{|\ker D_Z|}{|\operatorname{coker}D_Z|}.
\]

The formal ratios use the cardinality convention of `linearRatio`. For the arithmetic endomorphism of a torus, the kernel and cokernel are finite. No exactness assumption on taking inertia coinvariants is used.
