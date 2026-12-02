# Integral conjugation of a split subtorus into a maximal split torus

`exists_integral_conj_factor_of_characterKernel` works with a smooth integral
model `M` over a Henselian discrete valuation ring with algebraically closed
residue field. Let `s : S → G` be a split subtorus of the connected reductive
generic group and `t : T → G` a maximal split torus. Assume that the images of
their character-kernel points lie in `M.integralPoints`. The theorem produces
`c ∈ M.integralPoints` and a morphism `φ : S → T` with
`s ≫ (G.innerIso c).hom = CommGroupScheme.groupHom φ ≫ t`.

`SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_bounded` extends
each torus to a closed split torus of `M`, with an explicit isomorphism identifying
its generic fibre. Both integral inclusions factor through the relative
identity component `N` because the tori are geometrically connected.
`HenselianTorusLifting.containingMaximalData` enlarges the integral torus over `S`
to a torus with maximal special fibre. Since the residue field is separably
closed, this containing torus is split. The integral torus over `T` is maximal
split on the generic fibre by the identification with `T`.

`henselianSplitTorusConjugatorOfResidueGeneric` supplies an integral point of
`N` conjugating the containing torus to the integral torus over `T`.
`SplitTorusConjugator.generic_comm` gives the generic conjugation equation.
Composing it with the inclusion of the torus over `S` and the generic
identifications gives `φ` and the stated factorization. The neutral model
inclusion sends the conjugator to an integral point of `M` over the same
generic point.

The split closures, containing torus, and conjugation use the Library's
forms of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Propositions B.2.4 (p. 656) and 8.2.1 (pp. 286–287). This combination
supplies the torus step of Lemma 14.8.1 and the integral conjugator used
to transfer the apartment.
