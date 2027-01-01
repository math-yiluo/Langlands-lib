# Extending the local vanishing from detected classes

`DenseReduction.Statement` is a conditional step in the first reduction
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* II,
X.3.5, pp. 1164–1165. It combines the extension argument of X.3.7,
pp. 1170–1171, with the multipliers obtained in X.7.7, pp. 1237–1240.

For a row over \(\delta\), write \(c(f)\) for the auxiliary evaluation of
the normalized constant term and \(b(f)\) for the corresponding evaluation
of the inserted difference. The key identity reads \(b(f)=s(\delta)c(f)\).

* At a finite place `auxiliaryValue` and `almostAuxiliaryValue` use the
  X.3.5 (1) sum. Against the discriminant-normalized neutral orbital
  integral at \(a\) the coefficient is
  \(\Delta(\delta_1,a)[M^a(F):M_a(F)]^{-1}\), with the full centralizer
  in the numerator and its identity component in the denominator.
  Neither sum includes a separate square root of the twist determinant.
* In the real coordinates `RealKey.Data.value` uses the full-centralizer
  orbital integral. Its coefficient is the absolute twist determinant
  times the extended transfer factor times `sourceRoot`, the square
  root of the source discriminant with the moving torus removed.

Within each convention the two evaluations use identical coefficients
and representatives. No further scalar enters the quotient at a
detecting test.

`Available A i` asks for a local prescription trivial at the distinguished
place and, for every Galois realization of bounded degree, a tested
comparison over the extension. The two evaluations above the place may
scale by the same unit. At the other tested places the comparison requires
agreement of the weighted integrals. This is the input for applying
`SplitReduction.Statement` to one class.

`finiteRows` and `realRows` each include the points at which the ordinary
row vanishes identically. The other points come from detected classes
with such a prescription. At a finite place `Choice` keeps the finite
family fixed. At infinity the specified chart must occur at an infinite
place of the tested system. Density is taken **after** projection from
the auxiliary group.

Given the named inputs, finite realization and coverage, and density in
each finite target, every canonical multiplier at that place is zero.
The weighted integrals agree for every test whose germ vanishes along
the exceptional set, hence on all tests if that set is empty. At infinity,
under the regularity and both density assumptions displayed in the
statement, every canonical multiplier vanishes and the transferred
difference is zero on every row and every test. The existence of the
comparisons and the density assertions remain hypotheses. Inversion at
infinity and removal of the finite exceptional restriction are separate
steps.
