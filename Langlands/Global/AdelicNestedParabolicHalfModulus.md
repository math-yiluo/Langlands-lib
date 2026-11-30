# Half-modulus transitivity for nested standard parabolics

Let `fam` be a standard parabolic family of `G` and `I ≤ J` two standard indices,
so that the parabolic `P_I` is contained in `P_J`. Inside the Levi `M_J` there is
the intrinsic standard family `fam.intrinsicStandardFamily J`, and `I` defines a
standard index `fam.intrinsicStandardIndex J I h` of it. Write `P'` for the
corresponding parabolic of `M_J`; its image in `G` is `M_J ∩ P_I`.

`NestedParabolicHalfModulusStatement` asserts that the embedding of `P'` into `G`
factors through a homomorphism `b : P' ⟶ P_I`, and that for every adelic point `q`
of `P'`

\[
\delta_{P_I}^{1/2}(b(q)) \;=\; \delta_{P_J}^{1/2}(q)\,\delta_{P'}^{1/2}(q),
\]

where the first factor on the right is the half modulus of `P_J` at the image of
`q` under `P' ⟶ M_J ⟶ P_J`, and the last is the half modulus of `P'` in the
intrinsic family. The half moduli are the complex-valued functions
`StandardParabolicFamily.halfModulus`.

## Proof

`nestedParabolicHalfModulus` takes the nested Levi parabolic data of
`standardNestedLeviParabolic` and its intrinsic presentation
(`intrinsicPresentation`), whose lemma `range_intrinsicParabolic` identifies the
range of `P'` in `M_J` with the preimage of `P_I`. This gives `b` and, on adelic
points, the equality of the image of `P'` with the intersection of the images of
`M_J` and `P_I`.

The adelic points of `P_J` have a semidirect decomposition into the images of
`M_J` and of the unipotent radical `U_J`, with continuous projection
(`exists_semidirect_parabolicImage`). The image of `U_J` is contained in the image
of `P_I` (`range_normalUnipotent_le_nestedParabolic`), so the decomposition
restricts to the image of `P_I`, with Levi factor the image of `P'` and the same
radical. The modular character of a semidirect product at a point `m` of its Levi
factor is the modular character of the factor at `m` times the modulus of
conjugation by `m` on the radical (`modularCharacter_levi`). Applied to `P_I` this
gives the modular character of `P'` times that conjugation modulus. Applied to
`P_J`, whose Levi factor `M_J(𝔸)` is unimodular
(`modularCharacter_eq_one_of_isConnectedReductive`), it identifies the same
conjugation modulus with the modular character of `P_J`. Hence the modular
character of `P_I` at `b(q)` is the product of those of `P'` at `q` and of `P_J` at
the image of `q`. Each half modulus is the square root of the modular character
(`halfModulus_eq_sqrt_modularCharacter`), which gives the identity.

## Source

This is the transitivity of the modulus used for normalized induction in stages.
In P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
109107, it underlies the characterization (4.1), §4.1, p. 16, of the relative
Eisenstein series `E^Q_P` by the Eisenstein series of `P ∩ M_Q` in `M_Q`: the
inducing data on `P ∩ M_Q` are normalized by the half modulus of that parabolic of
`M_Q`. The identity is not stated in the source; it is derived here from the
Library's semidirect decomposition of the adelic points of a standard parabolic.
