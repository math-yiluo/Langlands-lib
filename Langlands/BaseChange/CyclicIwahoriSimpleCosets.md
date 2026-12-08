# Adjacent-transposition Iwahori double cosets

Let \(F\) be a nonarchimedean local field, \(\mathcal O_F\) its valuation
ring and \(k\) its residue field. In \(\mathrm{GL}_{m+1}(F)\) let \(I\) be
the standard Iwahori, the inverse image of the upper triangular subgroup of
\(\mathrm{GL}_{m+1}(k)\) under reduction from \(\mathrm{GL}_{m+1}(\mathcal O_F)\).
For adjacent indices \(j=i+1\), let \(s\) be their permutation matrix. The
declaration `simpleCosetEquiv` identifies \(k\) with the set of left cosets
of \(I\cap sIs^{-1}\) in \(I\). It sends \(a\in k\) to the coset represented
by \(u(a)=1+\widetilde a E_{ij}\), where \(\widetilde a\) is the lift supplied
by `IntegralReduction.residueSection`.
`CyclicIwahoriSimpleCosetsStatement` expresses bijectivity of this assignment.

The proof of `mem_conjIntersection_simple_iff` reduces the conjugation
condition modulo the maximal ideal. Simultaneously exchanging rows \(i,j\)
and columns \(i,j\) of an upper triangular matrix moves its \((i,j)\) entry
below the diagonal. Every other entry below the diagonal comes from an entry
that was already below the diagonal. Consequently \(g\in I\) lies in the
intersection exactly when \(\bar g_{ij}=0\).

The reduction of \(u(a)\) is \(1+aE_{ij}\). Multiplication by its inverse
subtracts \(a\) times row \(j\) from row \(i\), so the \((i,j)\) entry of
\(\overline{u(a)^{-1}g}\) is \(\bar g_{ij}-a\bar g_{jj}\). The diagonal
entry \(\bar g_{jj}\) is nonzero by triangularity and invertibility.
Thus \(a=\bar g_{ij}/\bar g_{jj}\) gives a representative of the coset of
\(g\). Taking \(g=u(b)\) shows that the cosets of \(u(a)\) and \(u(b)\)
coincide exactly when \(a=b\).

This rank-one double-coset computation underlies the finite Hecke generator
\(T_s=\mathbf 1_{IsI}\) used by Waldspurger. It gives the representatives
\(u(a)s\) for the left cosets of \(I\) in \(IsI\), by right
multiplication of the coset representatives in \(I\) by \(s\).

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, V.1–V.2 (printed p. 866).
The paper uses the adjacent-transposition double-coset indicators with
Iwahori volume one. The explicit reduction and transvection argument above
gives their coset decomposition. [Original paper](https://doi.org/10.4153/CJM-1991-049-5)
