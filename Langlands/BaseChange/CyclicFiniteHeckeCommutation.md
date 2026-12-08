# The left and right finite Hecke actions in inverse Weyl coordinates

The coordinate operator \(T_s^L\) of an actual normalized finite simple
double-coset operator sends \(x(w)\) to the combination of \(x(sw)\) and
\(x(w)\) given by the order of the adjacent pair under \(w^{-1}\).
The right formula \(T_t^R\) uses \(wt\) and the order under \(w\).
Inversion of the Weyl argument conjugates one formula into the other.

`leftSimple_mul_rightSimple` proves \(T_s^L T_t^R=T_t^R T_s^L\)
directly. Let \(s=(i,j)\) and \(t=(k,l)\) be adjacent transpositions.
If \(w\) sends the pair \(\{k,l\}\) to \(\{i,j\}\), then \(sw=wt\).
On the two coordinates in this orbit the left and right formulas
coincide. Otherwise the left swap preserves the order of the images
of \(k,l\), and the right swap preserves the inverse order of \(i,j\).
Expanding either composition gives the same coefficients at
\(w,sw,wt,swt\).

The rational simple operator is a linear combination of \(T_t^R\)
and the identity, so it commutes with \(T_s^L\).
`leftSimple_eq_evaluate_doubleCoset` identifies \(T_s^L\) at the
residue cardinality with the actual Hecke action on the fixed principal
series.

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, V.2, finite and
localized generators (printed pp. 866–867), and V.4, intertwining of
Hecke modules (printed pp. 868–870).
[Original paper](https://doi.org/10.4153/CJM-1991-049-5)
