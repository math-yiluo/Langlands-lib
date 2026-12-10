# Integrality from the away Weil pairing

For an abelian scheme over a connected locally noetherian base, consider a
homomorphism to its dual with denominators prime to \(p\).
`DualWitness.HasIntegralAwayWeilPairing` requires its rational Weil pairing
to take values in the integral away Tate twist on pairs of integral vectors
at the chosen point. At one algebraically closed point this suffices for
`DualWitness.exists_actual_of_awayWeil_integral`, which
produces an actual homomorphism with the specified localization. The
prime-to-\(p\) torsion orders are assumed to be units on the base. The
pairing uses a supplied dual witness, the Picard and tensor prerequisites
of `AbelianScheme.Prerequisites`, and finite Weil transition compatibility.
The reflection theorem also uses finiteness and étaleness of invertible
torsion. These last two inputs are supplied by `relativeFiniteWeilTransition`
and `torsionFiniteEtale`, respectively.

The proof clears a prime-to-\(p\) denominator \(n\). The Weil pairing for the
numerator on integral vectors is divisible by \(n\) in the integral Tate twist.
The twist injects into its rationalization by the prime and away decomposition
of the full twist. Evaluation at \(n\), surjectivity of the integral Tate
projection and nondegeneracy of the actual finite Weil pairing show that the
numerator kills \(n\)-torsion at the chosen point. Dividing the Tate image by
\(n\) gives the integral image hypothesis of `Tate.exists_homToHomP_eq_of_away_image`.
The finite Weil argument is the integrality step in Lan, *Arithmetic
Compactifications of PEL-Type Shimura Varieties* (2008), Proposition 1.4.3.3.
