# Pointwise central equations for regular Haar densities

`HarishChandraRegularEigenfunctionStatement` applies to a finite-dimensional
Hausdorff second-countable real Lie group of the Harish-Chandra class with its
Borel measurable structure and a two-sided Haar measure \(\mu\). The function
\(\Theta\) is continuous on the regular set and represents an invariant
eigendistribution \(T\). For every smooth compactly supported test \(\phi\),
the product \(\phi\Theta\) is integrable and \(T(\phi)=\int\phi\Theta\,d\mu\).

At each regular point the statement gives an open neighborhood \(V\) in the
regular set and a smooth compactly supported function \(f\) agreeing with
\(\Theta\) on \(V\). For every central element \(z\) and scalar \(c\) such that
\(T(L_z\phi)=cT(\phi)\) for every test \(\phi\), the same \(V\) and \(f\)
satisfy \(R_z f=cf\) throughout \(V\).

The proof uses `hasSmoothLocalHaarDensityOn_regular` to obtain a smooth density.
Equality against tests supported in the neighborhood yields almost everywhere
equality with the given representative. Continuity and positivity of Haar
measure on nonempty open sets give pointwise equality. Multiplication by a
cutoff gives the compact test. `HasSmoothLocalHaarDensityOn.exists_test_eqOn`
applies this localization to any set carrying the local densities and a
continuous representative.

For each central element, `harishChandraCentralTestTransposition` moves the
right action on the compact test to the left action on a second test supported
in the neighborhood. Locality keeps this second test within the neighborhood
after differentiation. The distribution equation then gives equality of the
pairings with the right derivative and with the eigenvalue times the compact
test. The same uniqueness argument gives the pointwise equation.
`eqOn_rightRegularTestEnvelopingAction_of_local_pairing` also applies when the
pairing after the central action represents a different continuous function.
