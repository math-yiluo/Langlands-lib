# Global and finite-place fundamental cocycles for Tate's diagram

This gives the global component and the finite-place components in the
full idèle version of Kaletha, *Global rigid inner forms* (2018), §3.1.
The normalization here is that of the fundamental classes themselves.

`tateFamily` uses `ClassFieldTheory.Global.fundamentalClass_exists` for
the family `GaloisCohomology.brauerInvariantFamily` with arithmetic
Frobenius normalization. The theorem `tateFamily_spec` records generation,
restriction, inflation and compatibility at finite places. At a level
field $E/F$, `Index.tateGlobal` is a normalized representative of this
family's class in $H^2(\operatorname{Gal}(E/F),C(E))$.

At a finite place $v$, let $w$ be the place of $E$ selected by the
chosen embedding. The exact image and injectivity of the relative
invariant give a unique class of invariant $1/[E_w:F_v]$ in
$\mathbf Q/\mathbf Z$. Choose a normalized representative
`finiteFundamental` with values in $E_w^\times$. The cocycle
`Index.tateFinite` is the result of `finiteEntry`, which pulls back by
`finiteDecomposition` and puts the values in the single coordinate $w$
of the idèles. Equivariance follows from the decomposition identity
for the chosen place. The same operations applied to a comparison
cochain give `finiteEntry_congr`, hence `tateFinite_eq` for every
representative with the prescribed invariant.

For $v\in S$, `tateFinite_compatible` proves that projecting this local
cocycle to idèle classes and restricting the global one give the same
cohomology class. Pull back the comparison cochain from the global
family's finite-place compatibility by `finiteDecomposition`. Its
cochain identity becomes the required one by `finiteDecomposition_spec`.
