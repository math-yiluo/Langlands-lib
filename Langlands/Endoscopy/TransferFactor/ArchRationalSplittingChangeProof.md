# Change of rational splitting at infinity

`Arch.Weil.innerFormSplittingChange` proves
[`Arch.Weil.InnerFormSplittingChangeStatement`](RationalSplittingChange.md)
for a characteristic-zero field isomorphic to $\mathbb R$ or $\mathbb C$.
It compares two witnessed relative values with the inner twist and the two
strongly regular pairs fixed. The rational splittings on the simply connected
cover must satisfy `IsSplittingConjugation`.

This is Langlands and Shelstad, *On the definition of transfer factors*
(1987), Lemma 3.2.A, applied to the relative product of §3.7 (pp. 22, 28 of
the retained text). The argument compares both first factors using the same
dual point on the quotient torus of §3.4, p. 26.

## The sign pairing

Take the fixed dual point $\kappa$ of the torus $U$ supplied by the first
witness for $\Delta_{III_1}$. The proof uses
[`Arch.torusDuality`](ArchDualityProof.md) and `exists_hom_hasSignValue_iff`
to view pairing with $\kappa$ as a character $\chi$ on $H^1(F,U)$.
For either map $l:T_{\rm sc}\to U$, the cocharacter identities in
`IsSUElement` and `IsDeltaIValue` show that the dual point used in $\Delta_I$
is the pullback of $\kappa$.

By the [cocycle calculation](RationalSplittingCocycle.md), the new splitting
cocycle is $zy$, where $z$ is the old one and $y$ lifts the central defect
$g\sigma(g)^{-1}$. The private lemma `changeValue` uses the character law on
$H^1(F,T_{\rm sc})$ and `hasSignValue_torusH1Map` to obtain
$$
 \Delta_I^{\rm new}=\Delta_I^{\rm old}\,\chi(l_*[y]).
$$
The equality for the selected values follows in `compareChoice` from
`IsDeltaIValue.unique_of_rootDatum`.

## Cancellation and choice independence

For the first witness, keep both choices, the twisting cochain, the quotient
and the relative $\Delta_{III_1}$ witness. Rebuild the two proofs of
admissibility with the new first factors. In the [archimedean product](ArchFactors.md)
$Q=\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}^{\mathrm{placePower}(F)}$,
only $\Delta_I$ involves the changed splitting, so the other factors retain
their values. For the two maps $l,m$ and lifts $y,y'$,
`RationalChange.images_eq` gives $l_*[y]=m_*[y']$. The common unit obtained
by applying $\chi$ cancels in the ratio of the two products $Q$.

The resulting witness has the original value and the new splitting.
[`Arch.Weil.Inner.independence`](ArchInnerIndependenceProof.md) now compares
it with the second witness, including any changes of auxiliary choices,
twisting cochain or quotient presentation. This use of fixed-splitting
independence needs no separate application of `IsBaseChangePointIso`.
