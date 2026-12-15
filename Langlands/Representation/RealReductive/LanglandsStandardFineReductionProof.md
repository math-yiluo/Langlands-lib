# Fine realization on the full Levi

`langlandsStandardFineReduction` proves `LanglandsStandardFineReductionStatement` using the unitary part of the tempered embedding hypothesis (Clozel–Delorme 1990, §2.1, pp. 198–199). This supplies the fine realization for the standard modules used in the triangular expansion motivated by Vogan 1981, Proposition 6.6.7(c), pp. 415–416.

## Passing from the zero Levi to the full Levi

Let $L=MA$ be the full Levi of the inducing parabolic. The tempered representation $\sigma$ of $M$ is unitary since the zero group of $M$ is all of $M$. Compose its action with the continuous projection of $L$ to its zero group followed by the identification of this group with $M$. This gives a unitary representation $\pi$ whose restriction to $M$ is $\sigma$ (`extend`). Irreducibility follows by restriction. The two maximal compact subgroups give identical finite vectors. Transport Haar measure on the zero group of $M$ to that of $L$ by their canonical isomorphism. Pullback along this isomorphism identifies the coefficient integrals for every $p>2$, so $\pi$ is tempered (`extend_tempered`).

The outer Langlands parameter may be complex. The open chamber condition concerns its real part, and the argument for the refinement works with the whole complex parameter.

The full Levi satisfies the connected real points hypothesis. Tempered embedding applied there gives a fine basic induction with imaginary parameter, isometrically equivalent to $\pi$. Now `ParabolicPair.exists_fineBasicRefinement` refines the outer induction in stages. It returns fine data for the ambient group with the original inducing universe and a continuous equivalence of Hilbert representations.

## Passing to Harish-Chandra modules

For the resulting basic data, take a theta-stable Cartan subalgebra and the infinitesimal character of the inducing representation. Choose a Harish-Chandra parameter for this character. The normalized induction theorem `inducedInfinitesimalCharacter` then gives a character acting on the entire induced module (`basic_character`).

The Hilbert equivalence induces an equivalence of Harish-Chandra modules. Pull the character back along this equivalence. Admissibility follows from induction of the original irreducible unitary inducing representation, and admissibility with a fixed infinitesimal character implies finite length (`conclude`).
