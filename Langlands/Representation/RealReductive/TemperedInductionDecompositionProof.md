# Finite orthogonal decomposition of normalized tempered induction

The inducing irreducible tempered representation is unitary because the
zero Levi equals its zero group. Its Harish-Chandra space is dense in its
nonzero Hilbert space, so the scalar action of the enveloping centre
determines an algebra character. We choose a θ-stable Cartan of the zero
Levi and use `harishChandraParameterExistence` to obtain a parameter for
this character. The theorem `inducedInfinitesimalCharacter` gives the
ambient infinitesimal character.
The group central character is obtained from the covariance of smooth
induced vectors.

The imaginary exponent gives unitarity by `isUnitary_normalizedInduction`.
The compact Frobenius map transfers admissibility from the inducing
representation by `isAdmissible_normalizedInduction`. These two steps use
Knapp, *Representation Theory of Semisimple Groups* (1986), §VII.2(1),
printed pp. 169–170, and the proof of Proposition 8.4 with Remark (1),
printed pp. 207–208. The theorem `infinitesimalCharacterFiniteLength`
applies to the admissible Harish-Chandra module with this infinitesimal
character. Its descending chain condition suffices for
`unitaryFiniteLengthDecomposition` to give finitely many pairwise orthogonal
closed irreducible invariant subspaces that span the induced Hilbert space.
Each subspace carries the restricted action and embeds by its isometric
inclusion. The theorem `unitaryInductionTempered` gives temperedness of
the induced representation. Temperedness and the two character properties
descend along these inclusions. The use of Harish-Chandra submodules for the closed
Hilbert summands follows Wallach, *Real Reductive Groups I* (1988),
§§3.4.9–3.4.12, printed pp. 85–86.
