# Irreducibility under exchange of two covered cuspidal blocks

`kpTwoBlockSwapIrreducibility` proves
`KPTwoBlockSwapIrreducibilityStatement`: for irreducible quasicuspidal
genuine \(\rho_1,\rho_2\) of the same rank, normalized induction of a
realization of \((\rho_1\otimes\rho_2)_\omega\) is irreducible exactly
when normalized induction of a realization of
\((\rho_2\otimes\rho_1)_\omega\) is irreducible.

The two-block shape determines a subset \(I\) of the simple roots. By
`isKPStandardCuspidal_of_isGenuineMetaplecticTensorProduct`, the
metaplectic tensor product \(\tau\) of the quasicuspidal factors has zero
proper normalized Jacquet modules in the covered Levi of \(I\). The
section lift \(g\) of the block permutation normalizes this Levi and lies
outside it. `kpTwoBlockWeylConjugate` gives a realization \(X\) of the
exchanged tensor product and a linear equivalence intertwining the
conjugate of \(\tau\) by \(g\) with \(X\). The inverse \(g^{-1}\) is a
lifted permutation carrying \(I\) to itself, so \(\tau\) and \(X\) are
associated cuspidal data.

`kpLeviCuspidalJordanHolder`, applied in the covered Levi of the full
set of simple roots, gives the inductions of \(\tau\) and \(X\) the same
composition factors, counted with multiplicity. An object with the
factors of a simple object is simple, so one induction is irreducible
exactly when the other is. `kpStandardLeviUnivEquiv` identifies the
Levi of the full root set with the ambient cover, and
`kpAmbientInductionIso` transfers the equivalence to the ambient
normalized induction. Finally `kpProduct_irreducibility_independent`,
using `kpMetaplecticTensorProduct`, replaces \(X\) by the given
realization \(\tau'\), which may use another comparison cochain.

This is the irreducibility consequence of Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*,
Representation Theory 27 (2023), Proposition 5.2(3) and (5), printed p. 1069.
[Journal article](https://doi.org/10.1090/ert/659)
