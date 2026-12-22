# Common Haar coordinate for a real K-space

The transfer maps of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.2.4 (p. 35) and I.4.11 (pp. 95–96) carry a Haar
line. The distribution maps of I.5.7 carry its dual. The following is a
coordinate construction for a K-space once compatible Haar normalizations
are chosen on its components.

For each component take the actual `HaarLine.Mes` in the coordinate of
`D.dg`, the group measure used for orbital integration. `common` is the
submodule of tuples with equal coordinates in all components. Its underlying
space `Mes C` is a line. Indeed `coord` reads one coordinate on the nonempty
family and has inverse sending a scalar to the family of vectors with that
coordinate. `coord_at` shows that any component works, and `atComponent`
identifies its projection with a linear equivalence. This describes the
diagonal for any supplied family of normalizations. It assumes the intended
compatibility of the component measures for its geometric interpretation.

Evaluation on the vector of coordinate one identifies the dual line with
$\mathbb C$. `testCoord` and `distCoord` apply the respective coordinates
in tensor products. `pairing_tmul` proves the contraction formula
$\langle d\otimes m,f\otimes n\rangle=m(n)\,L(d)(f)$ for any linear
realization $L$ of distributions on tests. It expands $n$ in the common
coordinate and uses linearity in each factor.
