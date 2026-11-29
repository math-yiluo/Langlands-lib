# Parameters for the parabolic inside the target Levi

For \(L\le J\), restriction from \(P_L\) to the parabolic \(P_L\cap M_J\) of \(M_J\) identifies their rational character lattices. The identification transports an ambient Eisenstein twist to the relative series inside \(M_J\) in Delorme’s constant term formula (4.2)–(4.3), §4.1, pp. 16–17. [On the spectral theorem of Langlands](https://doi.org/10.1016/j.aim.2023.109107)

`innerParabolicFactor_maps` uses the pullback description of \(P_L\cap M_J\) to construct a retraction from \(P_L\) and to factor the standard Levi \(M_L\) through this inner parabolic. The retraction makes character restriction surjective. Restricting further to \(M_L\) proves injectivity, since restriction from a parabolic to its Levi is injective.

`nestedLeviParameterRestriction` extends this lattice equivalence to the complex character spaces. The real scalar extension commutes with multiplication by \(i\) into the complex parameter spaces. Its surjectivity identifies the entire imaginary axes under the complex equivalence.
