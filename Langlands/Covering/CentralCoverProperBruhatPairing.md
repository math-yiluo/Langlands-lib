# Cuspidal pairing of a proper Bruhat term

Let \(P_{J_1}\) and \(P_J\) be standard parabolics with \(J_1 \subsetneq J\). The parabolic of \(M_J\) attached to this inclusion is proper. `CoverProperBruhatPairingStatement` concerns a sum over the image of \(P_J(F)\) modulo the smaller rational parabolic. The summand on the covering group is continuous and invariant under the smaller lifted rational parabolic and lifted radical. The sum of its absolute values has a polynomial height bound.

The theorem `coverProperBruhatPairing` proves that every translate of this sum gives an integrable pairing with each intrinsic cuspidal automorphic test on the norm-one rational quotient of the covering Levi. The integral is zero.

The norm-one rational cosets reindex the sum by `coverTsum_innerAmbientCosets_eq`. This lemma applies the linear coset identity to the values obtained by evaluating the summand at the rational lifts. In the covering Levi, the intrinsic radical lift and the ambient radical lift agree after applying the pullback map. Their projections agree and uniqueness of lifts follows from power surjectivity on the unipotent radical. Cuspidality gives zero constant term along the proper radical. The absolute bound, submultiplicativity of the height, and rapid decay on rational orbit representatives give a uniform bound on the tested sum. The proper parabolic unfolding theorem then gives integrability and vanishing.

This is the covering form of the cancellation used when testing the proper terms of the geometric lemma of Bernstein and Lapid, *On the meromorphic continuation of Eisenstein series*, §§6.2 and 6.10. Their norm-one pairing is (6.8), and the geometric expansion is (6.17). [Journal article](https://doi.org/10.1090/jams/1020)
