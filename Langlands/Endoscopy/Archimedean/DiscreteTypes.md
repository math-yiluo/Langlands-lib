# Compact representations detect finitely many discrete series

`Langlands.Endoscopy.Archimedean.DiscreteTypesStatement` uses an inner type group $R$ with connected norm-one group $^0G$. Write $S$ for `R.zeroReductive hR` and fix a Haar measure on $^0S$ and a compact Cartan algebra $\mathfrak t$ of $S$.

Let $\tau$ be a matrix representation of the maximal compact subgroup $K$ of $S$. Say that $\pi$ is detected when $\operatorname{Hom}_K(\tau,\pi)$ is nonzero. The statement gives two conclusions.

* Only finitely many parameters on $\mathfrak t$ label detected discrete series.
* There is a finite set of detected irreducible discrete series containing a representative of each equivalence class of such representations. Here the discrete series can be given without parameters.

The matrix representation can be reducible, as happens upon restriction to a Levi subgroup. No continuity hypothesis on $\tau$ is needed. Only its images under intertwiners into Hilbert representations are used.

This is a derived step toward the finite spectral support assertion of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1), p. 461. A compact highest weight in a nonzero intertwiner image gives an exponential character among the matrix coefficients of $\tau$ on the exponential of $\mathfrak t$. Independence of distinct characters bounds the set of possible weights. `DiscreteCompactStatement` converts this into a parameter bound, and `DiscreteSeriesParametrizationStatement` identifies the associated equivalence classes. This treats the connected discrete series before parabolic induction.
