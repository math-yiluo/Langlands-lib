# Smooth duality for normalized induction on a covered general linear group

The modular character is preserved by a proper surjective homomorphism, since
pushforward sends Haar measure to Haar measure and commutes with right
translation. Apply this to the projection of the cover and to the block
projection of the covered Levi. The linear general linear group and the finite
product of the linear blocks are unimodular.

The integral subgroup meets every coset of the linear parabolic. Its inverse
image is compact, so the covered parabolic quotient is compact. The split
radical is a limit of compact subgroups. The modular character formula in
continuous semidirect coordinates therefore identifies the parabolic modular
character with the Haar modulus of conjugation on the split radical.

The compact-quotient pairing for normalized induction now identifies the
smooth dual of the induction with induction of the smooth dual from the same
parabolic. `ClosedSemidirect.Character.normalizedInductionIso` compares the
two implementations of normalized induction. The resulting isomorphism lies
in the genuine category with the inverse character of the covering kernel.
The inducing representation is assumed admissible. The compact quotient
also gives admissibility of its normalized induction through
`normalizedInductionFunctor_obj_isAdmissible`.

These are the induction properties used by Kaplan, Lapid and Zou, §5.1
and Proposition 5.2(2), pp. 1067 and 1069. [Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
